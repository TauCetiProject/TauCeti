/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.NonUnitalNonAssocAlgebra
public import Mathlib.Algebra.Lie.Submodule
public import Mathlib.RingTheory.Derivation.Lie
import TauCeti.Algebra.Lie.AdjointAction.Basic
import TauCeti.RingTheory.Derivation.Leibniz

/-!
# Derivations of a non-associative algebra

A **derivation** of an algebra `A` is a linear map `D` obeying the Leibniz rule
`D (x * y) = D x * y + x * D y`.  Nothing in that rule asks the multiplication to be associative,
commutative or unital, and the derivations of any algebra are closed under the commutator
`⁅D, E⁆ = D ∘ E - E ∘ D`, so they always form a Lie algebra `Der A`.  Mathlib has this construction
twice over, but only in special cases: `Derivation R A M` needs `A` commutative and associative, and
`LieDerivation R L M` needs the multiplication to be a Lie bracket.  Two of the exceptional Lie
algebras are derivation algebras of algebras of neither kind -- `G₂ = Der 𝕆` for the octonions
(`TauCeti.Octonion`) and `F₄ = Der H₃(𝕆)` for the Albert algebra -- so this file builds `Der A` for
an arbitrary non-unital non-associative algebra, and records that both Mathlib constructions are
instances of it.

## Main definitions

* `TauCeti.derivationLieAlgebra R A`: the derivations of `A`, as a Lie subalgebra of
  `Module.End R A`.
* `TauCeti.innerDerivation`: for an associative algebra, the inner derivations `z ↦ ⁅z, -⁆`, as a
  homomorphism of Lie algebras `A →ₗ⁅R⁆ Der A`.
* `TauCeti.stableDerivations`: the Lie subalgebra of derivations preserving a fixed submodule.
* `TauCeti.stableDerivations.lieSubmodule`: that submodule, as a Lie module over the derivations
  preserving it.
* `TauCeti.derivationLieAlgebraCongr`: an isomorphism of algebras induces an isomorphism of their
  derivation Lie algebras, by conjugation.

## Main results

* `TauCeti.derivationLieAlgebra.leibniz`: the Leibniz rule, and its operator form
  `TauCeti.derivationLieAlgebra.lie_mulLeft`: `⁅D, L_a⁆ = L_{D a}`;
  `TauCeti.derivationLieAlgebra.apply_one_eq_zero`: a derivation of a unital algebra kills the
  unit; and `TauCeti.derivationLieAlgebra.apply_mul_eq_zero`: its constants are closed under
  multiplication.
* `TauCeti.derivationLieAlgebra.pow_mem_of_nsmul_eq_zero`: in characteristic `p`, the `p`-th
  power of a derivation is a derivation.
* `TauCeti.ad_mem_derivationLieAlgebra_commutatorRing`: the adjoint action of a Lie algebra is by
  derivations -- the Jacobi identity in Leibniz form; and
  `TauCeti.ad_mem_derivationLieAlgebra`: the same for the commutator of an associative algebra.
* `TauCeti.lie_innerDerivation`: the bracket `⁅D, ad z⁆` of a derivation with an inner derivation
  is the inner derivation `ad (D z)`.
* `TauCeti.derivationLieAlgebraCongr_eq_add_innerDerivation`: an algebra automorphism `e` with
  `e ∘ D = (D + ad c) ∘ e` conjugates the derivation `D` to `D + ad c`.
* `TauCeti.derivationLieAlgebra.map_lie_apply` and
  `TauCeti.derivationLieAlgebra.map_apply_of_eq_add_innerDerivation`: an additive map which
  intertwines derivations intertwines their brackets, and a ring homomorphism which intertwines
  derivations intertwines their changes by inner derivations.
* `TauCeti.derivationEquivDerivationLieAlgebra`: for a commutative associative algebra, `Der A` is
  Mathlib's `Derivation R A A` with its Lie structure.
* `TauCeti.derivationLieAlgebraCommutatorRingEquivLieDerivation`: for a Lie algebra `L`, the
  derivations of the underlying non-associative algebra `CommutatorRing L` are Mathlib's
  `LieDerivation R L L`.

## Implementation notes

`Der A` is a *bundled Lie subalgebra* of `Module.End R A` rather than a fresh carrier type with
hand-built instances: the `LieRing` and `LieAlgebra R` structures, the `Module R`-structure, the
action of `Der A` on `A` as a Lie module, and the lattice API then all come from Mathlib's
`LieSubalgebra`, and the only thing left to prove is that the commutator of two derivations is a
derivation.  This is also why the base is a `CommRing` and `A` a `NonUnitalNonAssocRing`: a Lie ring
is an additive *group*, so the semiring-level hypotheses under which the Leibniz rule still makes
sense do not suffice to make `Der A` one.

The Leibniz rule is preserved by sums and by scalar multiples because the multiplication of `A` is
`R`-bilinear, and by the commutator because the mixed terms `D x * E y` and `E x * D y` occur
in the expansions of both `D (E (x * y))` and `E (D (x * y))` and cancel on subtraction. The
remaining terms give the Leibniz rule for `⁅D, E⁆`.

The Lie bracket of `Module.End R A` is the ring commutator, which Mathlib deliberately keeps out of
the global instance set (`LieRing.ofAssociativeRing`) because it clashes with the module action; it
is a local instance here, exactly as in `Mathlib/Algebra/Lie/OfAssociative.lean`.  A file consuming
`derivationLieAlgebra` needs the same `attribute [local instance 100] LieRing.ofAssociativeRing`
line in order to *state* facts about `Module.End R A` as a Lie algebra, but not in order to use
`↥(derivationLieAlgebra R A)`, whose own Lie structure is carried by the subalgebra.

The simp-normal form of the action of a derivation is the application `(D : Module.End R A) x` of
the underlying linear map: Mathlib's `LieSubalgebra.coe_bracket_of_module` and
`Module.End.lie_apply` already rewrite the Lie bracket `⁅D, x⁆` into it, and those two lemmas
together with `LieHom.lie_apply` likewise evaluate the commutator `⁅D, E⁆` of two derivations, so no
lemma of this file needs to say so.

The `_apply` and `_symm_apply` lemmas of `derivationEquivDerivationLieAlgebra` and
`derivationLieAlgebraCommutatorRingEquivLieDerivation` are proved by `rfl`, and no rewriting lemma
could replace it: those two equivalences are *defined* to be the identity on the underlying linear
map, so the right-hand side of each lemma is literally the `toFun`/`invFun` field of the structure
instance just above it.  Mathlib proves the same shape the same way (`LieEquiv.ofSubalgebras_apply`,
`LinearEquiv.lieConj_apply`).  The point of stating them is precisely that no *consumer* then has to
unfold the definition.  The parentheses in `(rfl)` are the module system's: the definitions' bodies
are not `@[expose]`d, so a bare `rfl` -- whose proof term is exported -- fails with "not a
definitional equality", while the parenthesised form elaborates inside this module, where the bodies
are visible.  By contrast `derivationLieAlgebraCongr` is *not* the identity but a composite of
`LieEquiv.ofSubalgebras` and `LinearEquiv.lieConj`, so its two lemmas are proved from those
constructions' own `apply` lemmas rather than by unfolding.

## References

* N. Jacobson, *Lie Algebras* (1962), Chapter I, §2, and Chapter VII.
-/

public section

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

section Defs

variable (R : Type u) (A : Type v) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- **The derivation Lie algebra** `Der A` of a non-unital non-associative `R`-algebra `A`: the
`R`-linear maps `D : A → A` satisfying the Leibniz rule `D (x * y) = D x * y + x * D y`, a Lie
subalgebra of `Module.End R A` under the commutator bracket. -/
def derivationLieAlgebra : LieSubalgebra R (Module.End R A) where
  carrier := {D | ∀ x y : A, D (x * y) = D x * y + x * D y}
  add_mem' hD hE x y := by
    simp only [LinearMap.add_apply, hD x y, hE x y, add_mul, mul_add]
    abel
  zero_mem' x y := by simp
  smul_mem' r _ hD x y := by
    simp only [LinearMap.smul_apply, hD x y, smul_add, smul_mul_assoc, mul_smul_comm]
  lie_mem' hD hE x y := by
    simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, hE x y, hD x y, map_add,
      hD _ y, hD x _, hE _ y, hE x _, sub_mul, mul_sub]
    abel

variable {R A}

@[simp]
theorem mem_derivationLieAlgebra {D : Module.End R A} :
    D ∈ derivationLieAlgebra R A ↔ ∀ x y : A, D (x * y) = D x * y + x * D y :=
  Iff.rfl

namespace derivationLieAlgebra

/-- **The Leibniz rule**: a derivation differentiates each factor of a product. -/
@[simp]
theorem leibniz (D : derivationLieAlgebra R A) (x y : A) :
    (D : Module.End R A) (x * y)
      = (D : Module.End R A) x * y + x * (D : Module.End R A) y :=
  D.property x y

/-- The commutator of a derivation with left multiplication is left multiplication by its value. -/
theorem lie_mulLeft (D : derivationLieAlgebra R A) (a : A) :
    ⁅(D : Module.End R A), LinearMap.mulLeft R a⁆ =
      LinearMap.mulLeft R ((D : Module.End R A) a) := by
  ext b
  simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
    LinearMap.mulLeft_apply, leibniz, add_sub_cancel_right]

/-- **The constants of a derivation are closed under multiplication**: if `D` kills `x` and `y`
then it kills `x * y`.  Together with linearity this says that the kernel of a derivation is an
`R`-submodule of `A` closed under multiplication -- a subalgebra where `A` is unital and
associative enough for `Subalgebra` to be available. -/
theorem apply_mul_eq_zero {D : derivationLieAlgebra R A} {x y : A}
    (hx : (D : Module.End R A) x = 0) (hy : (D : Module.End R A) y = 0) :
    (D : Module.End R A) (x * y) = 0 := by
  rw [leibniz, hx, hy, zero_mul, mul_zero, add_zero]

/-- A derivation is determined by its values. -/
@[ext]
theorem ext {D E : derivationLieAlgebra R A}
    (h : ∀ x : A, (D : Module.End R A) x = (E : Module.End R A) x) : D = E :=
  Subtype.ext (LinearMap.ext h)

/-- **The `p`-th power of a derivation in characteristic `p`.** If `p` is prime and `p • x = 0`
for every `x : A`, then the `p`-th power of a derivation of `A` is again a derivation: in the
general Leibniz rule `Module.End.pow_apply_mul_of_leibniz` every binomial coefficient
`p choose i` with `0 < i < p` is divisible by `p`. Neither associativity nor commutativity of the
multiplication is used. This is `Module.End.pow_leibniz_of_nsmul_eq_zero` for derivations. -/
theorem pow_mem_of_nsmul_eq_zero (D : derivationLieAlgebra R A) {p : ℕ} [Fact p.Prime]
    (hA : ∀ x : A, p • x = 0) : (D : Module.End R A) ^ p ∈ derivationLieAlgebra R A :=
  mem_derivationLieAlgebra.2 (Module.End.pow_leibniz_of_nsmul_eq_zero (leibniz D) hA)

end derivationLieAlgebra

end Defs

section Stabilizer

variable (R : Type u) {A : Type v} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- The derivations of `A` that preserve the submodule `S`, as a Lie subalgebra of `Der(A)`. -/
-- Closure under the Lie bracket holds because the commutator of two endomorphisms preserving a
-- submodule again preserves that submodule.
def stableDerivations (S : Submodule R A) : LieSubalgebra R (derivationLieAlgebra R A) where
  carrier := {D | ∀ x ∈ S, (D : Module.End R A) x ∈ S}
  zero_mem' _ _ := S.zero_mem
  add_mem' hD hE x hx := S.add_mem (hD x hx) (hE x hx)
  smul_mem' r D hD x hx := S.smul_mem r (hD x hx)
  lie_mem' := by
    intro D E hD hE x hx
    -- The nested Lie-subalgebra coercions hide that this bracket is the commutator of
    -- endomorphisms.
    change (D : Module.End R A) ((E : Module.End R A) x) -
      (E : Module.End R A) ((D : Module.End R A) x) ∈ S
    exact S.sub_mem (hD _ (hE x hx)) (hE _ (hD x hx))

/-- Membership in `stableDerivations R S` means pointwise preservation of `S`. -/
@[simp]
theorem mem_stableDerivations (S : Submodule R A) (D : derivationLieAlgebra R A) :
    D ∈ stableDerivations R S ↔ ∀ x ∈ S, (D : Module.End R A) x ∈ S :=
  Iff.rfl

/-- The submodule `S`, as a Lie submodule of `A` over the derivations preserving it. Through this
Lie submodule, Mathlib equips the quotient `A ⧸ S` with its action by stable derivations. -/
-- `@[expose]` is mandated by the compiler, not an optional leak of the body: the quotient type
-- `A ⧸ lieSubmodule R S` is the type `A ⧸ S` only after the `toSubmodule` field is unfolded, and
-- an exported statement may unfold only exposed definitions.  Without it, any downstream statement
-- reading the quotient action as an endomorphism of `A ⧸ S` -- `TauCeti.derivationQuotientHom`,
-- say -- fails to elaborate.
@[expose]
def stableDerivations.lieSubmodule (S : Submodule R A) :
    LieSubmodule R (stableDerivations R S) A where
  toSubmodule := S
  lie_mem {D x} hx := (mem_stableDerivations R S D).mp D.property x hx

/-- The underlying submodule of `stableDerivations.lieSubmodule R S` is `S`. -/
@[simp]
theorem stableDerivations.coe_lieSubmodule (S : Submodule R A) :
    (stableDerivations.lieSubmodule R S : Submodule R A) = S :=
  rfl

/-- Membership in `stableDerivations.lieSubmodule R S` is membership in `S`. -/
@[simp]
theorem stableDerivations.mem_lieSubmodule (S : Submodule R A) (x : A) :
    x ∈ stableDerivations.lieSubmodule R S ↔ x ∈ S :=
  Iff.rfl

/-- A derivation preserving two submodules preserves their intersection. -/
theorem mem_stableDerivations_inf {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    (S T : Submodule R A) (D : TauCeti.derivationLieAlgebra R A)
    (hS : D ∈ TauCeti.stableDerivations R S) (hT : D ∈ TauCeti.stableDerivations R T) :
    D ∈ TauCeti.stableDerivations R (S ⊓ T) := by
  rw [TauCeti.mem_stableDerivations]
  intro x hx
  rw [Submodule.mem_inf] at hx ⊢
  exact ⟨hS x hx.1, hT x hx.2⟩

/-- A derivation preserving every submodule in a family preserves their intersection. -/
theorem mem_stableDerivations_iInf {R A ι : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    (S : ι → Submodule R A) (D : TauCeti.derivationLieAlgebra R A)
    (hS : ∀ i, D ∈ TauCeti.stableDerivations R (S i)) :
    D ∈ TauCeti.stableDerivations R (⨅ i, S i) := by
  rw [mem_stableDerivations]
  intro x hx
  rw [Submodule.mem_iInf] at hx ⊢
  intro i
  exact (mem_stableDerivations R (S i) D).1 (hS i) x (hx i)

end Stabilizer

section Unital

variable {R : Type u} {A : Type v} [CommRing R] [NonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- **A derivation of a unital algebra kills the unit**: `1 = 1 * 1` forces `D 1 = D 1 + D 1`.
Only unitality is used, not associativity. -/
@[simp]
theorem derivationLieAlgebra.apply_one_eq_zero (D : derivationLieAlgebra R A) :
    (D : Module.End R A) 1 = 0 := by
  simpa using derivationLieAlgebra.leibniz D 1 1

end Unital

section Associative

variable (R : Type u) {A : Type v} [CommRing R] [Ring A] [Algebra R A]

/-- **The commutator of an associative algebra acts by derivations**: `ad z : a ↦ ⁅z, a⁆` obeys the
Leibniz rule, which for the commutator bracket is the associativity of the multiplication. -/
theorem ad_mem_derivationLieAlgebra (z : A) :
    LieAlgebra.ad R A z ∈ derivationLieAlgebra R A := by
  refine mem_derivationLieAlgebra.2 fun a b => ?_
  simp only [LieAlgebra.ad_apply, Ring.lie_def, sub_mul, mul_sub, mul_assoc]
  abel

/-- **The inner derivations** of an associative algebra `A`: the assignment `z ↦ ⁅z, -⁆`, as a
homomorphism of Lie algebras from `A` under its commutator bracket to `Der A`.  It is the adjoint
action `LieAlgebra.ad` with its codomain cut down to the derivations. -/
def innerDerivation : A →ₗ⁅R⁆ derivationLieAlgebra R A where
  toFun z := ⟨LieAlgebra.ad R A z, ad_mem_derivationLieAlgebra R z⟩
  map_add' z w := Subtype.ext (map_add (LieAlgebra.ad R A) z w)
  map_smul' r z := Subtype.ext (map_smul (LieAlgebra.ad R A) r z)
  map_lie' {z w} := Subtype.ext <| by
    rw [LieSubalgebra.coe_bracket]
    exact LieHom.map_lie (LieAlgebra.ad R A) z w

@[simp]
theorem coe_innerDerivation (z : A) :
    (innerDerivation R z : Module.End R A) = LieAlgebra.ad R A z :=
  (rfl)

/-- A central element induces the zero inner derivation. -/
theorem innerDerivation_eq_zero_of_mem_center {z : A} (hz : z ∈ Subalgebra.center R A) :
    innerDerivation R z = 0 := by
  ext a
  simp [coe_innerDerivation, (TauCeti.LieAlgebra.ad_eq_zero_iff_mem_center (R := R) z).mpr hz]

/-- **The bracket of a derivation with an inner derivation is inner**: `⁅D, ad z⁆ = ad (D z)`.
This is the identity making the image of `innerDerivation` an ideal of `Der A`. It is the
associative-algebra analogue of Mathlib's `LieDerivation.lie_der_ad_eq_ad_der`. -/
theorem lie_innerDerivation (D : derivationLieAlgebra R A) (z : A) :
    ⁅D, innerDerivation R z⁆ = innerDerivation R ((D : Module.End R A) z) := by
  ext a
  simp only [LieSubalgebra.coe_bracket, Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
    coe_innerDerivation, LieAlgebra.ad_apply, map_sub, derivationLieAlgebra.leibniz]
  abel

variable {R} in
/-- Changing both derivations by inner derivations changes their bracket by the inner
derivation of `D c - E b + [b,c]`. -/
theorem add_innerDerivation_lie_add_innerDerivation (D E : derivationLieAlgebra R A) (b c : A) :
    ⁅D + innerDerivation R b, E + innerDerivation R c⁆ =
      ⁅D, E⁆ + innerDerivation R (D.val c - E.val b + ⁅b, c⁆) := by
  rw [add_lie, lie_add, lie_add, ← lie_skew (innerDerivation R b) E]
  rw [lie_innerDerivation, lie_innerDerivation, map_add, map_sub, LieHom.map_lie]
  abel

variable {R} in
/-- **A derivation kills the scalars**: it vanishes on the image of `algebraMap`. This is the
analogue of Mathlib's `Derivation.map_algebraMap`. -/
@[simp]
theorem derivationLieAlgebra.map_algebraMap (D : derivationLieAlgebra R A) (r : R) :
    (D : Module.End R A) (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, derivationLieAlgebra.apply_one_eq_zero, smul_zero]

end Associative

section Congr

variable {R : Type u} {A : Type v} {B : Type w} [CommRing R]
  [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
  [NonUnitalNonAssocRing B] [Module R B] [SMulCommClass R B B] [IsScalarTower R B B]

/-- Conjugation by a multiplicative linear equivalence preserves and reflects the derivation
property. The multiplicativity condition is unbundled because Mathlib has no equivalence type for
non-unital non-associative algebras. -/
theorem lieConj_mem_derivationLieAlgebra_iff {e : A ≃ₗ[R] B}
    (he : ∀ x y : A, e (x * y) = e x * e y) {D : Module.End R A} :
    e.lieConj D ∈ derivationLieAlgebra R B ↔ D ∈ derivationLieAlgebra R A := by
  rw [mem_derivationLieAlgebra, mem_derivationLieAlgebra, e.surjective.forall₂]
  simp only [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply, ← he,
    LinearEquiv.symm_apply_apply, ← map_add, e.injective.eq_iff]

/-- **Derivation algebras are transported along isomorphisms of algebras.**  A multiplicative
`R`-linear equivalence `e : A ≃ₗ[R] B` conjugates derivations of `A` to derivations of `B`, and the
resulting map is an isomorphism of Lie algebras.  This is the tool that transports `Der` between two
models of the same algebra -- two constructions of the split octonions, say. -/
def derivationLieAlgebraCongr (e : A ≃ₗ[R] B) (he : ∀ x y : A, e (x * y) = e x * e y) :
    derivationLieAlgebra R A ≃ₗ⁅R⁆ derivationLieAlgebra R B :=
  LieEquiv.ofSubalgebras _ _ e.lieConj <| by
    refine SetLike.ext fun D => ?_
    obtain ⟨D, rfl⟩ := e.lieConj.surjective D
    simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom, EquivLike.apply_eq_iff_eq,
      exists_eq_right, lieConj_mem_derivationLieAlgebra_iff he]

@[simp]
theorem derivationLieAlgebraCongr_apply (e : A ≃ₗ[R] B) (he : ∀ x y : A, e (x * y) = e x * e y)
    (D : derivationLieAlgebra R A) (x : B) :
    (derivationLieAlgebraCongr e he D : Module.End R B) x
      = e ((D : Module.End R A) (e.symm x)) := by
  simp only [derivationLieAlgebraCongr, LieEquiv.ofSubalgebras_apply, LinearEquiv.lieConj_apply,
    LinearEquiv.conj_apply_apply]

@[simp]
theorem derivationLieAlgebraCongr_symm_apply (e : A ≃ₗ[R] B)
    (he : ∀ x y : A, e (x * y) = e x * e y) (D : derivationLieAlgebra R B) (x : A) :
    ((derivationLieAlgebraCongr e he).symm D : Module.End R A) x
      = e.symm ((D : Module.End R B) (e x)) := by
  simp only [derivationLieAlgebraCongr, LieEquiv.ofSubalgebras_symm_apply,
    LinearEquiv.lieConj_symm, LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_symm]

end Congr

section CongrInner

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

/-- If conjugating the derivation `δ` by an algebra automorphism `e` adds the inner derivation
`ad c`, in the sense that `e ∘ δ = (δ + ad c) ∘ e`, then the automorphism of the Lie algebra of
derivations induced by `e` sends `δ` to `δ + ad c`. -/
theorem derivationLieAlgebraCongr_eq_add_innerDerivation {e : A ≃ₐ[R] A}
    {δ : derivationLieAlgebra R A} {c : A}
    (h : ∀ x, e ((δ : Module.End R A) x) = (δ : Module.End R A) (e x) + ⁅c, e x⁆) :
    derivationLieAlgebraCongr e.toLinearEquiv (fun x y ↦ by simp) δ = δ + innerDerivation R c := by
  ext x
  simpa using h (e.symm x)

/-- If conjugating the derivation `δ` by a ring automorphism `φ` adds the inner derivation `ad c`,
then `δ` precomposed with `φ⁻¹` is `δ + ad c` followed by `φ⁻¹`. -/
theorem derivationLieAlgebra.apply_ringEquiv_symm_apply {φ : A ≃+* A}
    {δ : derivationLieAlgebra R A} {c : A}
    (h : ∀ x, φ ((δ : Module.End R A) x) = (δ : Module.End R A) (φ x) + ⁅c, φ x⁆) (x : A) :
    (δ : Module.End R A) (φ.symm x) =
      φ.symm (((δ + innerDerivation R c : derivationLieAlgebra R A) : Module.End R A) x) := by
  rw [RingEquiv.eq_symm_apply, h]
  simp

/-- If conjugating the derivation `δ` by a ring automorphism `φ` adds the inner derivation `ad c`,
then conjugating `δ + ad f` by `φ` adds the inner derivation of `c + (φ f - f)`. -/
theorem derivationLieAlgebra.ringEquiv_apply_add_innerDerivation_apply {φ : A ≃+* A}
    {δ : derivationLieAlgebra R A} {c : A}
    (h : ∀ x, φ ((δ : Module.End R A) x) = (δ : Module.End R A) (φ x) + ⁅c, φ x⁆)
    (f x : A) :
    φ (((δ + innerDerivation R f : derivationLieAlgebra R A) : Module.End R A) x) =
      ((δ + innerDerivation R f : derivationLieAlgebra R A) : Module.End R A) (φ x) +
        ⁅c + (φ f - f), φ x⁆ := by
  simp only [AddMemClass.coe_add, LinearMap.add_apply, coe_innerDerivation, LieAlgebra.ad_apply,
    map_add, h, Ring.lie_def, map_sub, map_mul, add_mul, mul_add, sub_mul, mul_sub]
  abel

end CongrInner

section Intertwining

variable {K L B C F : Type*} [CommRing K] [CommRing L] [FunLike F B C] {φ : F}

/-- If an additive map `φ : B → C` intertwines the derivations `P` with `Q` and `P'` with `Q'`, it
intertwines the brackets `⁅P, P'⁆` and `⁅Q, Q'⁆`. The derivations of `B` and `C` may be linear over
different rings. -/
theorem derivationLieAlgebra.map_lie_apply [NonUnitalNonAssocRing B] [Module K B]
    [SMulCommClass K B B] [IsScalarTower K B B] [NonUnitalNonAssocRing C] [Module L C]
    [SMulCommClass L C C] [IsScalarTower L C C] [AddMonoidHomClass F B C]
    {P P' : derivationLieAlgebra K B} {Q Q' : derivationLieAlgebra L C}
    (hP : ∀ x, φ ((P : Module.End K B) x) = (Q : Module.End L C) (φ x))
    (hP' : ∀ x, φ ((P' : Module.End K B) x) = (Q' : Module.End L C) (φ x)) (x : B) :
    φ ((⁅P, P'⁆ : derivationLieAlgebra K B).val x) =
      (⁅Q, Q'⁆ : derivationLieAlgebra L C).val (φ x) := by
  simp only [LieSubalgebra.coe_bracket, Ring.lie_def, LinearMap.sub_apply,
    _root_.mul_apply_eq_comp, map_sub, hP, hP']

/-- If a ring homomorphism `φ : B → C` intertwines the derivations `P` with `Q`, it intertwines
`P + ad b` with `Q + ad (φ b)`. The changed derivations and the image of `b` are given up to
equalities. -/
theorem derivationLieAlgebra.map_apply_of_eq_add_innerDerivation [Ring B] [Algebra K B] [Ring C]
    [Algebra L C] [NonUnitalRingHomClass F B C] {P P' : derivationLieAlgebra K B}
    {Q Q' : derivationLieAlgebra L C}
    (hP : ∀ x, φ ((P : Module.End K B) x) = (Q : Module.End L C) (φ x)) {b : B} {c : C}
    (hb : φ b = c) (h : P' = P + innerDerivation K b) (h' : Q' = Q + innerDerivation L c) (x : B) :
    φ ((P' : Module.End K B) x) = (Q' : Module.End L C) (φ x) := by
  simp [h, h', hP, hb, Ring.lie_def]

end Intertwining

section Commutative

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

/-- **Mathlib's `Derivation R A A` is `Der A`.**  For a commutative associative algebra the two
Leibniz rules `D (x * y) = D x * y + x * D y` and `D (x * y) = x • D y + y • D x` say the same
thing, and both Lie structures are the commutator of `Module.End R A`, so the identity on
underlying linear maps is an isomorphism of Lie algebras. -/
def derivationEquivDerivationLieAlgebra : Derivation R A A ≃ₗ⁅R⁆ derivationLieAlgebra R A where
  toFun D := ⟨(D : A →ₗ[R] A), fun x y => by
    simp only [Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
    ring⟩
  invFun D := Derivation.mk' (D : Module.End R A) fun x y => by
    rw [D.property x y]
    simp only [smul_eq_mul]
    ring
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  left_inv _ := rfl
  right_inv _ := rfl

-- `(rfl)` here and below is the whole content of the lemma: `derivationEquivDerivationLieAlgebra`
-- keeps the underlying linear map, so the right-hand side *is* its `toFun`/`invFun` field.  See the
-- implementation notes for why the parentheses are needed.
@[simp]
theorem derivationEquivDerivationLieAlgebra_apply (D : Derivation R A A) (x : A) :
    (derivationEquivDerivationLieAlgebra D : Module.End R A) x = D x :=
  (rfl)

@[simp]
theorem derivationEquivDerivationLieAlgebra_symm_apply (D : derivationLieAlgebra R A) (x : A) :
    derivationEquivDerivationLieAlgebra.symm D x = (D : Module.End R A) x :=
  (rfl)

end Commutative

section Lie

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The two spellings of the Leibniz rule on a Lie ring agree: the symmetric form
`⁅D x, y⁆ + ⁅x, D y⁆` that `derivationLieAlgebra` inherits from the multiplication of
`CommutatorRing L`, and the form `⁅x, D y⁆ - ⁅y, D x⁆` that `LieDerivation` is stated with because a
Lie algebra carries no right action.  They differ by skew symmetry alone, so neither linearity of
`D` nor the base ring plays any part. -/
theorem leibniz_add_iff_leibniz_sub {D : L → L} :
    (∀ x y : L, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆) ↔
      ∀ x y : L, D ⁅x, y⁆ = ⁅x, D y⁆ - ⁅y, D x⁆ := by
  have key : ∀ x y : L, ⁅D x, y⁆ = -⁅y, D x⁆ := fun x y => (lie_skew (D x) y).symm
  constructor <;> intro h x y <;> rw [h x y, key x y] <;> abel

/-- **Membership in `Der (CommutatorRing L)` is exactly the defining condition of a
`LieDerivation R L L`.**  Regarding a Lie algebra as a non-associative algebra with `x * y = ⁅x, y⁆`
turns the defining condition of `derivationLieAlgebra` into `D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆`, which
`TauCeti.leibniz_add_iff_leibniz_sub` rewrites into the skew form. -/
@[simp]
theorem mem_derivationLieAlgebra_commutatorRing_iff_apply_lie_eq_sub {D : Module.End R L} :
    D ∈ derivationLieAlgebra R (CommutatorRing L) ↔
      ∀ x y : L, D ⁅x, y⁆ = ⁅x, D y⁆ - ⁅y, D x⁆ :=
  mem_derivationLieAlgebra.trans leibniz_add_iff_leibniz_sub

/-- **The adjoint action is by derivations**: `ad x` lies in `Der (CommutatorRing L)`, which is
exactly the Jacobi identity in Leibniz form. -/
theorem ad_mem_derivationLieAlgebra_commutatorRing (x : L) :
    LieAlgebra.ad R L x ∈ derivationLieAlgebra R (CommutatorRing L) :=
  mem_derivationLieAlgebra.mpr fun (y z : L) => leibniz_lie x y z

/-- **Mathlib's `LieDerivation R L L` is `Der (CommutatorRing L)`.**  For the non-associative
algebra underlying a Lie algebra the two Leibniz rules agree by
`TauCeti.mem_derivationLieAlgebra_commutatorRing_iff_apply_lie_eq_sub`, and both Lie structures are
the commutator of the endomorphism ring, so the identity on underlying linear maps is an isomorphism
of Lie algebras. -/
def derivationLieAlgebraCommutatorRingEquivLieDerivation :
    derivationLieAlgebra R (CommutatorRing L) ≃ₗ⁅R⁆ LieDerivation R L L where
  toFun D := ⟨D.val, mem_derivationLieAlgebra_commutatorRing_iff_apply_lie_eq_sub.mp D.property⟩
  invFun D := ⟨(D : L →ₗ[R] L),
    mem_derivationLieAlgebra_commutatorRing_iff_apply_lie_eq_sub.mpr fun x y =>
      D.apply_lie_eq_sub x y⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  left_inv _ := rfl
  right_inv _ := rfl

-- As above, `(rfl)` is the whole content: this equivalence too keeps the underlying linear map.
@[simp]
theorem derivationLieAlgebraCommutatorRingEquivLieDerivation_apply
    (D : derivationLieAlgebra R (CommutatorRing L)) (x : L) :
    derivationLieAlgebraCommutatorRingEquivLieDerivation D x = D.val x :=
  (rfl)

@[simp]
theorem derivationLieAlgebraCommutatorRingEquivLieDerivation_symm_apply
    (D : LieDerivation R L L) (x : L) :
    (derivationLieAlgebraCommutatorRingEquivLieDerivation.symm D).val x = D x :=
  (rfl)

end Lie

end TauCeti
