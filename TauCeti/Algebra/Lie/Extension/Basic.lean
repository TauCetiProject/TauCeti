/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.Extension
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.RingTheory.Finiteness.Prod
public import TauCeti.Algebra.Lie.SemiDirect.Basic
-- Proof-only: bracket-span membership for perfect Lie algebras.
import TauCeti.Algebra.Lie.BaseChange.Perfect

/-!
# Extensions built from 2-cocycles

A 2-cocycle `c` of a Lie algebra `L` with values in an `L`-module `M` shears the bracket of `L × M`.
Mathlib's `LieAlgebra.ofTwoCocycle c` is this Lie algebra, and Mathlib packages it as an extension
(`LieAlgebra.Extension.ofTwoCocycle`) only when `M` is itself given the structure of an abelian Lie
algebra.

This file supplies cocycle-model constructions for arbitrary coefficient modules `M`,
and comparisons with extensions whose kernels are themselves abelian Lie algebras:

* `LieAlgebra.ofProdLinearEquiv`: the identification `LieAlgebra.ofProd` with `L × M` as a linear
  equivalence, so that finiteness transfers to `LieAlgebra.ofTwoCocycle c`;
* `LieAlgebra.ofTwoCocycle.proj`: the projection onto `L` as a surjective Lie algebra
  homomorphism, whose kernel `0 × M` is an abelian ideal;
* `LieAlgebra.ofTwoCocycle.map` and `LieAlgebra.ofTwoCocycle.mapEquiv`: for trivial coefficients,
  the morphisms and isomorphisms of central extensions `(x, m) ↦ (φ x, e m)` induced by a map `φ`
  of the quotients and a linear map `e` of the kernels carrying one cocycle to the other;
* `LieAlgebra.ofTwoCocycle.sectionOfVanishing` and
  `LieAlgebra.ofTwoCocycle.splitEquivOfVanishing`: the zero-coefficient Lie section over a
  subalgebra where the cocycle vanishes, and, for trivial coefficients, the direct-product
  splitting of its preimage;
* `LieAlgebra.ofTwoCocycle.derivation`: for trivial coefficients, the derivation
  `(x, m) ↦ (D x, 0)` induced by a derivation `D` of the quotient for which the cocycle is skew;
* `LieAlgebra.ofTwoCocycle.derivationExtension`: the semidirect sum `ofTwoCocycle c ⋊ R d`
  adjoining `derivation c D hD`, together with its inclusion `toDerivationExtension`, adjoined
  element `derivationElement`, projection `derivationProj`, mapping-out rule
  `derivationExtensionLift` / `derivationExtension_hom_ext`, and rescaling transport
  `smulMapDerivationHom` / `smulMapDerivationEquiv`;
* `LieAlgebra.ofTwoCocycle.centralElement`: for coefficients the trivial module `R`, the central
  element `K = (0, 1)`, which is nonzero over a nontrivial ring, and in terms of which every
  element is an element of `L` plus a multiple of `K`
  (`LieAlgebra.ofTwoCocycle.ofProd_eq_add_smul_centralElement`,
  `LieAlgebra.ofTwoCocycle.mem_ker_proj_comp_iff`,
  `LieAlgebra.ofTwoCocycle.exists_bracket_sum_pairing_eq_one`), remaining central in
  `derivationExtension`;
* `LieAlgebra.Extension.ofSurjective`: bundling a surjective Lie homomorphism `f : L →ₗ⁅R⁆ M` as an
  `Extension R f.ker M` with middle algebra `L`;
* `LieAlgebra.Extension.ofTwoCocycleEquiv`: the comparison of an extension with abelian kernel
  and a linear section with the model of Mathlib's native `Extension.twoCocycleOf`.

The construction of `map` and `mapEquiv` follows Mathlib's `LieAlgebra.LieEquiv.ofCoboundary`,
which identifies the extensions of cohomologous cocycles by acting on the coordinates of `ofProd`.
Here the coordinates are instead transformed by a map of quotients and a map of kernels.

These let structure theorems about abelian ideals, such as the existence of Levi complements, be
applied to the sheared Lie algebra, for instance to show that a 2-cocycle is a coboundary. The
morphisms of central extensions compare the extensions attached to proportional cocycles, and an
extension with its restriction to a subalgebra. The degree-one counterpart, the module sheared by
a Lie derivation, is `LieDerivation.ShearedModule` in `TauCeti.Algebra.Lie.Derivation.Cocycle`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §1.3, for cocycle models of extensions.
-/

public section

open LieModule.Cohomology

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]

namespace LieAlgebra

variable (c : twoCocycle R L M)

/-- The identification `LieAlgebra.ofProd` of `L × M` with the Lie algebra sheared by a 2-cocycle,
as a linear equivalence. -/
def ofProdLinearEquiv : (L × M) ≃ₗ[R] ofTwoCocycle c where
  __ := ofProd c
  map_add' := of_add c
  map_smul' := of_smul c

@[simp]
lemma coe_ofProdLinearEquiv : ⇑(ofProdLinearEquiv c) = ofProd c := (rfl)

@[simp]
lemma coe_ofProdLinearEquiv_symm : ⇑(ofProdLinearEquiv c).symm = (ofProd c).symm := (rfl)

instance [Module.Finite R L] [Module.Finite R M] : Module.Finite R (ofTwoCocycle c) :=
  Module.Finite.equiv (ofProdLinearEquiv c)

namespace ofTwoCocycle

/-- The projection of the Lie algebra sheared by a 2-cocycle onto `L`, as a Lie algebra
homomorphism. -/
def proj : ofTwoCocycle c →ₗ⁅R⁆ L where
  toFun x := ((ofProd c).symm x).1
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  map_lie' {_ _} := by simp [bracket_ofTwoCocycle]

@[simp]
lemma proj_apply (x : ofTwoCocycle c) : proj c x = ((ofProd c).symm x).1 := (rfl)

lemma proj_surjective : Function.Surjective (proj c) :=
  fun x ↦ ⟨ofProd c (x, 0), by simp⟩

lemma mem_ker_proj {x : ofTwoCocycle c} : x ∈ (proj c).ker ↔ ((ofProd c).symm x).1 = 0 :=
  LieHom.mem_ker

/-- The kernel `0 × M` of the projection is an abelian ideal. -/
instance : IsLieAbelian (proj c).ker where
  trivial a b := by
    have ha := (mem_ker_proj c).1 a.property
    have hb := (mem_ker_proj c).1 b.property
    refine Subtype.ext ((ofProd c).symm.injective ?_)
    simp [bracket_ofTwoCocycle, ha, hb]

/-- The zero-coefficient Lie section over a subalgebra on which the cocycle vanishes.
No triviality assumption on the coefficient action is needed. -/
def sectionOfVanishing (S : LieSubalgebra R L)
    (hc : ∀ x ∈ S, ∀ y ∈ S, (c : twoCochain R L M) x y = 0) :
    S →ₗ⁅R⁆ ofTwoCocycle c where
  toFun x := ofProd c (x, 0)
  map_add' _ _ := by simp [← of_add]
  map_smul' _ _ := by simp [← of_smul]
  map_lie' {x y} := by simp [bracket_ofTwoCocycle, hc x x.property y y.property]

/-- The section has zero coefficient coordinate. -/
@[simp]
lemma sectionOfVanishing_apply (S : LieSubalgebra R L)
    (hc : ∀ x ∈ S, ∀ y ∈ S, (c : twoCochain R L M) x y = 0) (x : S) :
    sectionOfVanishing c S hc x = ofProd c (x, 0) := (rfl)

/-- A central extension splits over a subalgebra where its cocycle vanishes. The coefficient
coordinate is expressed in any chosen abelian Lie algebra `N` linearly equivalent to `M`. -/
def splitEquivOfVanishing [LieModule.IsTrivial L M]
    {N : Type*} [LieRing N] [LieAlgebra R N] [IsLieAbelian N]
    (S : LieSubalgebra R L) (e : M ≃ₗ[R] N)
    (hc : ∀ x ∈ S, ∀ y ∈ S, (c : twoCochain R L M) x y = 0) :
    (S × N) ≃ₗ⁅R⁆ S.comap (proj c) where
  toFun p := ⟨ofProd c (p.1, e.symm p.2), by simp⟩
  invFun v := (⟨proj c v, v.property⟩, e ((ofProd c).symm v).2)
  left_inv p := by simp
  right_inv v := Subtype.ext (by simp [proj_apply])
  map_add' p q := Subtype.ext (by simp [← of_add])
  map_smul' r p := Subtype.ext (by simp [← of_smul])
  map_lie' {p q} := by
    apply Subtype.ext
    simp [bracket_ofTwoCocycle, trivial_lie_zero, hc p.1 p.1.property q.1 q.1.property,
      LieAlgebra.Prod.bracket_apply]

/-- Forward coordinates of the split preimage. -/
@[simp]
lemma coe_splitEquivOfVanishing [LieModule.IsTrivial L M]
    {N : Type*} [LieRing N] [LieAlgebra R N] [IsLieAbelian N]
    (S : LieSubalgebra R L) (e : M ≃ₗ[R] N)
    (hc : ∀ x ∈ S, ∀ y ∈ S, (c : twoCochain R L M) x y = 0) (p : S × N) :
    (splitEquivOfVanishing c S e hc p : ofTwoCocycle c) = ofProd c (p.1, e.symm p.2) :=
  (rfl)

/-- Inverse coordinates of the split preimage. -/
@[simp]
lemma splitEquivOfVanishing_symm_apply [LieModule.IsTrivial L M]
    {N : Type*} [LieRing N] [LieAlgebra R N] [IsLieAbelian N]
    (S : LieSubalgebra R L) (e : M ≃ₗ[R] N)
    (hc : ∀ x ∈ S, ∀ y ∈ S, (c : twoCochain R L M) x y = 0)
    (v : S.comap (proj c)) :
    (splitEquivOfVanishing c S e hc).symm v =
      (⟨proj c v, v.property⟩, e ((ofProd c).symm v).2) := (rfl)

section Trivial

/-! ### Morphisms of central extensions -/

variable {L' M' : Type*} [LieRing L'] [LieAlgebra R L'] [AddCommGroup M'] [Module R M']
  [LieRingModule L' M'] [LieModule R L' M'] [LieModule.IsTrivial L M] [LieModule.IsTrivial L' M']

/-- The morphism of central extensions `(x, m) ↦ (φ x, e m)` from the Lie algebra sheared by a
2-cocycle `c` with trivial coefficients to the one sheared by `c'`, for a Lie algebra morphism `φ`
and a linear map `e` of coefficients such that `c' (φ x) (φ y) = e (c x y)`.

With `φ` the identity this pushes an extension forward along a map of its kernels; with `e` the
identity it compares an extension with the pullback of another along `φ`. -/
def map (φ : L →ₗ⁅R⁆ L') (e : M →ₗ[R] M') (c' : twoCocycle R L' M')
    (h : ∀ x y, (c' : twoCochain R L' M') (φ x) (φ y) = e ((c : twoCochain R L M) x y)) :
    ofTwoCocycle c →ₗ⁅R⁆ ofTwoCocycle c' where
  toFun v := ofProd c' (φ ((ofProd c).symm v).1, e ((ofProd c).symm v).2)
  map_add' _ _ := by simp [← of_add]
  map_smul' _ _ := by simp [← of_smul]
  map_lie' {_ _} := by simp [bracket_ofTwoCocycle, trivial_lie_zero, h]

section Map

variable (φ : L →ₗ⁅R⁆ L') (e : M →ₗ[R] M') (c' : twoCocycle R L' M')
  (h : ∀ x y, (c' : twoCochain R L' M') (φ x) (φ y) = e ((c : twoCochain R L M) x y))

/-- A morphism of central extensions acts by `φ` on the first coordinate and `e` on the
second. -/
@[simp]
lemma map_ofProd (x : L) (m : M) : map c φ e c' h (ofProd c (x, m)) = ofProd c' (φ x, e m) :=
  (rfl)

@[simp]
lemma ofProd_symm_map (v : ofTwoCocycle c) :
    (ofProd c').symm (map c φ e c' h v) = (φ ((ofProd c).symm v).1, e ((ofProd c).symm v).2) :=
  (rfl)

/-- A morphism of central extensions lies over the morphism `φ` of the quotients. -/
lemma proj_map (v : ofTwoCocycle c) : proj c' (map c φ e c' h v) = φ (proj c v) :=
  (rfl)

/-- The identity morphism of a central extension. -/
@[simp]
lemma map_id : map c (LieHom.id : L →ₗ⁅R⁆ L) LinearMap.id c (fun _ _ ↦ rfl) = LieHom.id :=
  LieHom.ext fun _ ↦ rfl

/-- Morphisms of central extensions compose by composing the maps of quotients and kernels. -/
lemma map_comp {L'' M'' : Type*} [LieRing L''] [LieAlgebra R L''] [AddCommGroup M'']
    [Module R M''] [LieRingModule L'' M''] [LieModule R L'' M''] [LieModule.IsTrivial L'' M'']
    (φ' : L' →ₗ⁅R⁆ L'') (e' : M' →ₗ[R] M'') (c'' : twoCocycle R L'' M'')
    (h' : ∀ x y, (c'' : twoCochain R L'' M'') (φ' x) (φ' y) = e' ((c' : twoCochain R L' M') x y)) :
    (map c' φ' e' c'' h').comp (map c φ e c' h) =
      map c (φ'.comp φ) (e' ∘ₗ e) c'' (fun x y ↦ by simp [h', h]) :=
  LieHom.ext fun _ ↦ rfl

/-- A morphism of central extensions is injective when the maps of quotients and kernels are. -/
lemma map_injective (hφ : Function.Injective φ) (he : Function.Injective e) :
    Function.Injective (map c φ e c' h) :=
  (ofProd c').injective.comp ((hφ.prodMap he).comp (ofProd c).symm.injective)

/-- A morphism of central extensions is surjective when the maps of quotients and kernels are. -/
lemma map_surjective (hφ : Function.Surjective φ) (he : Function.Surjective e) :
    Function.Surjective (map c φ e c' h) :=
  (ofProd c').surjective.comp ((hφ.prodMap he).comp (ofProd c).symm.surjective)

end Map

variable (φ : L ≃ₗ⁅R⁆ L') (e : M ≃ₗ[R] M') (c' : twoCocycle R L' M')
  (h : ∀ x y, (c' : twoCochain R L' M') (φ x) (φ y) = e ((c : twoCochain R L M) x y))

/-- The isomorphism of central extensions `(x, m) ↦ (φ x, e m)` induced by isomorphisms `φ` of
the quotients and `e` of the kernels such that `c' (φ x) (φ y) = e (c x y)`. -/
def mapEquiv : ofTwoCocycle c ≃ₗ⁅R⁆ ofTwoCocycle c' where
  __ := map c φ.toLieHom e.toLinearMap c' h
  invFun := map c' φ.symm.toLieHom e.symm.toLinearMap c fun x y ↦ by
    simpa using congrArg e.symm (h (φ.symm x) (φ.symm y)).symm
  left_inv v := (ofProd c).symm.injective (by simp)
  right_inv v := (ofProd c').symm.injective (by simp)

@[simp]
lemma mapEquiv_ofProd (x : L) (m : M) :
    mapEquiv c φ e c' h (ofProd c (x, m)) = ofProd c' (φ x, e m) :=
  (rfl)

@[simp]
lemma ofProd_symm_mapEquiv (v : ofTwoCocycle c) :
    (ofProd c').symm (mapEquiv c φ e c' h v) = (φ ((ofProd c).symm v).1, e ((ofProd c).symm v).2) :=
  (rfl)

@[simp]
lemma mapEquiv_symm_ofProd (x : L') (m : M') :
    (mapEquiv c φ e c' h).symm (ofProd c' (x, m)) = ofProd c (φ.symm x, e.symm m) :=
  (rfl)

@[simp]
lemma toLieHom_mapEquiv :
    (mapEquiv c φ e c' h).toLieHom = map c φ.toLieHom e.toLinearMap c' h :=
  (rfl)

section Smul

/-- Scaling a 2-cocycle by `r : R` induces the morphism `(x, m) ↦ (x, r • m)` of central
extensions. -/
def smulMap (c' : twoCocycle R L M) (r : R) (hc : c' = r • c) :
    ofTwoCocycle c →ₗ⁅R⁆ ofTwoCocycle c' :=
  map c LieHom.id (r • LinearMap.id) c' fun x y ↦ by subst hc; simp

@[simp]
lemma smulMap_ofProd (c' : twoCocycle R L M) (r : R) (hc : c' = r • c) (x : L) (m : M) :
    smulMap c c' r hc (ofProd c (x, m)) = ofProd c' (x, r • m) :=
  map_ofProd c LieHom.id (r • LinearMap.id) c' _ x m

@[simp]
lemma ofProd_symm_smulMap (c' : twoCocycle R L M) (r : R) (hc : c' = r • c) (v : ofTwoCocycle c) :
    (ofProd c').symm (smulMap c c' r hc v) =
      (((ofProd c).symm v).fst, r • ((ofProd c).symm v).snd) :=
  ofProd_symm_map c LieHom.id (r • LinearMap.id) c' _ v

lemma proj_smulMap (c' : twoCocycle R L M) (r : R) (hc : c' = r • c) (v : ofTwoCocycle c) :
    proj c' (smulMap c c' r hc v) = proj c v :=
  proj_map c LieHom.id (r • LinearMap.id) c' _ v

/-- Scaling a 2-cocycle by a unit `u : Rˣ` induces the isomorphism `(x, m) ↦ (x, u • m)` of
central extensions. -/
def smulMapEquiv (c' : twoCocycle R L M) (u : Rˣ) (hc : c' = (u : R) • c) :
    ofTwoCocycle c ≃ₗ⁅R⁆ ofTwoCocycle c' :=
  mapEquiv c LieEquiv.refl (LinearEquiv.smulOfUnit u) c' fun x y ↦ by
    subst hc; simp [LinearEquiv.smulOfUnit, Units.smul_def]

@[simp]
lemma smulMapEquiv_ofProd (c' : twoCocycle R L M) (u : Rˣ) (hc : c' = (u : R) • c)
    (x : L) (m : M) :
    smulMapEquiv c c' u hc (ofProd c (x, m)) = ofProd c' (x, u • m) :=
  mapEquiv_ofProd c LieEquiv.refl (LinearEquiv.smulOfUnit u) c' _ x m

@[simp]
lemma ofProd_symm_smulMapEquiv (c' : twoCocycle R L M) (u : Rˣ) (hc : c' = (u : R) • c)
    (v : ofTwoCocycle c) :
    (ofProd c').symm (smulMapEquiv c c' u hc v) =
      (((ofProd c).symm v).fst, u • ((ofProd c).symm v).snd) :=
  ofProd_symm_mapEquiv c LieEquiv.refl (LinearEquiv.smulOfUnit u) c' _ v

@[simp]
lemma smulMapEquiv_symm_ofProd (c' : twoCocycle R L M) (u : Rˣ) (hc : c' = (u : R) • c)
    (x : L) (m : M) :
    (smulMapEquiv c c' u hc).symm (ofProd c' (x, m)) = ofProd c (x, u⁻¹ • m) :=
  mapEquiv_symm_ofProd c LieEquiv.refl (LinearEquiv.smulOfUnit u) c' _ x m

@[simp]
lemma toLieHom_smulMapEquiv (c' : twoCocycle R L M) (u : Rˣ) (hc : c' = (u : R) • c) :
    (smulMapEquiv c c' u hc).toLieHom = smulMap c c' (u : R) hc :=
  LieHom.ext fun v ↦ by
    obtain ⟨⟨x, m⟩, rfl⟩ := (ofProd c).surjective v; simp [Units.smul_def]

/-- The inverse of `smulMapEquiv` is the transport by the reciprocal unit `u⁻¹`. -/
theorem smulMapEquiv_symm (c' : twoCocycle R L M) (u : Rˣ) (hc : c' = (u : R) • c) :
    (smulMapEquiv c c' u hc).symm =
      smulMapEquiv c' c u⁻¹ (by rw [hc, smul_smul, Units.inv_mul, one_smul]) := by
  ext v; obtain ⟨⟨x, m⟩, rfl⟩ := (ofProd c').surjective v; simp

end Smul

section Derivation

variable (D : LieDerivation R L L)
  (hD : ∀ x y, (c : twoCochain R L M) (D x) y + (c : twoCochain R L M) x (D y) = 0)
include hD

/-- The derivation `(x, m) ↦ (D x, 0)` of the Lie algebra sheared by a 2-cocycle `c` with trivial
coefficients, for a derivation `D` of `L` which is skew for `c`:
`c (D x) y + c x (D y) = 0`. It kills the central kernel `0 × M`. -/
def derivation : LieDerivation R (ofTwoCocycle c) (ofTwoCocycle c) where
  toFun v := ofProd c (D ((ofProd c).symm v).1, 0)
  map_add' _ _ := by simp [← of_add]
  map_smul' _ _ := by simp [← of_smul]
  leibniz' v w := by
    -- Subtraction on the sheared Lie algebra is transported from `L × M`.
    have hsub (a b : ofTwoCocycle c) :
        (ofProd c).symm (a - b) = (ofProd c).symm a - (ofProd c).symm b := (rfl)
    refine (ofProd c).symm.injective (Prod.ext ?_ ?_)
    · simp [bracket_ofTwoCocycle, hsub, LieDerivation.apply_lie_eq_sub]
    · have h := hD ((ofProd c).symm v).1 ((ofProd c).symm w).1
      rw [← twoCochain_skew _ ((ofProd c).symm w).1] at h
      simp only [LinearMap.coe_mk, AddHom.coe_mk, bracket_ofTwoCocycle, hsub,
        Equiv.symm_apply_apply, trivial_lie_zero, sub_zero, add_zero, Prod.snd_sub,
        twoCochain_val_apply]
      rw [← h]
      abel

/-- The derivation acts by `D` on the first coordinate and kills the second. -/
@[simp]
lemma derivation_ofProd (x : L) (m : M) :
    derivation c D hD (ofProd c (x, m)) = ofProd c (D x, 0) :=
  (rfl)

@[simp]
lemma ofProd_symm_derivation (v : ofTwoCocycle c) :
    (ofProd c).symm (derivation c D hD v) = (D ((ofProd c).symm v).1, 0) :=
  (rfl)

/-- The derivation lies over `D`. -/
lemma proj_derivation (v : ofTwoCocycle c) : proj c (derivation c D hD v) = D (proj c v) :=
  (rfl)

end Derivation

section DerivationExtension

attribute [local instance 100] LieRing.ofAssociativeRing

variable (D : LieDerivation R L L)
  (hD : ∀ x y, (c : twoCochain R L M) (D x) y + (c : twoCochain R L M) x (D y) = 0)

/-- The derivation-extended central extension `ofTwoCocycle c ⋊ R d`, adjoining the lifted
derivation `derivation c D hD` to `ofTwoCocycle c`. -/
@[expose]
def derivationExtension : Type _ :=
  ofTwoCocycle c ⋊⁅(derivation c D hD).lineHom⁆ R

instance : LieRing (derivationExtension c D hD) :=
  inferInstanceAs (LieRing (ofTwoCocycle c ⋊⁅(derivation c D hD).lineHom⁆ R))

instance : LieAlgebra R (derivationExtension c D hD) :=
  inferInstanceAs (LieAlgebra R (ofTwoCocycle c ⋊⁅(derivation c D hD).lineHom⁆ R))

/-- The inclusion of `ofTwoCocycle c` into `derivationExtension c D hD`. -/
@[expose]
def toDerivationExtension : ofTwoCocycle c →ₗ⁅R⁆ derivationExtension c D hD :=
  SemiDirectSum.inl (derivation c D hD).lineHom

/-- The adjoined derivation element `d` of `derivationExtension c D hD`. -/
@[expose]
def derivationElement : derivationExtension c D hD :=
  SemiDirectSum.inr (derivation c D hD).lineHom (1 : R)

/-- The projection from `derivationExtension c D hD` onto the derivation coordinate `R`. -/
def derivationProj : derivationExtension c D hD →ₗ⁅R⁆ R :=
  SemiDirectSum.projr (derivation c D hD).lineHom

/-- The derivation projection vanishes on `ofTwoCocycle c`. -/
@[simp]
theorem derivationProj_toDerivationExtension (x : ofTwoCocycle c) :
    derivationProj c D hD (toDerivationExtension c D hD x) = 0 :=
  SemiDirectSum.projr_inl_apply (derivation c D hD).lineHom

/-- The derivation projection sends `derivationElement` to `1`. -/
@[simp]
theorem derivationProj_derivationElement :
    derivationProj c D hD (derivationElement c D hD) = 1 :=
  SemiDirectSum.projr_inr_apply (derivation c D hD).lineHom

/-- The linear equivalence identifying `derivationExtension c D hD` with `ofTwoCocycle c × R`. -/
def derivationToProd : derivationExtension c D hD ≃ₗ[R] ofTwoCocycle c × R :=
  SemiDirectSum.toProdl (derivation c D hD).lineHom

@[simp]
theorem derivationToProd_toDerivationExtension (x : ofTwoCocycle c) :
    derivationToProd c D hD (toDerivationExtension c D hD x) = (x, 0) :=
  (rfl)

@[simp]
theorem derivationToProd_derivationElement :
    derivationToProd c D hD (derivationElement c D hD) = (0, 1) :=
  (rfl)

/-- Reconstructing an element of `derivationExtension` from `ofTwoCocycle c × R` coordinates. -/
theorem derivationToProd_symm_apply (x : ofTwoCocycle c) (t : R) :
    (derivationToProd c D hD).symm (x, t) =
      toDerivationExtension c D hD x + t • derivationElement c D hD :=
  (derivationToProd c D hD).injective (by rw [map_add, map_smul]; simp)

/-- The second coordinate under `derivationToProd` is `derivationProj`. -/
theorem snd_derivationToProd (y : derivationExtension c D hD) :
    (derivationToProd c D hD y).snd = derivationProj c D hD y :=
  (rfl)

/-- The Lie bracket in `derivationExtension c D hD` in `ofTwoCocycle c × R` coordinates. -/
theorem derivationToProd_lie (x y : derivationExtension c D hD) :
    derivationToProd c D hD ⁅x, y⁆ =
      (⁅(derivationToProd c D hD x).fst, (derivationToProd c D hD y).fst⁆ +
          (derivationToProd c D hD x).snd •
            derivation c D hD (derivationToProd c D hD y).fst -
          (derivationToProd c D hD y).snd •
            derivation c D hD (derivationToProd c D hD x).fst, 0) :=
  congrArg (derivationToProd c D hD) (LieDerivation.lie_lineHom_eq_mk (derivation c D hD) x y)

/-- The Lie bracket in `derivationExtension c D hD` in `(L × M) × R` coordinates. -/
theorem derivationToProd_lie_ofProd (x y : derivationExtension c D hD) :
    let px := (ofProd c).symm (derivationToProd c D hD x).fst
    let py := (ofProd c).symm (derivationToProd c D hD y).fst
    let ax := (derivationToProd c D hD x).snd
    let ay := (derivationToProd c D hD y).snd
    derivationToProd c D hD ⁅x, y⁆ =
      (ofProd c (⁅px.fst, py.fst⁆ + ax • D py.fst - ay • D px.fst,
        (c : twoCochain R L M) px.fst py.fst), 0) := by
  dsimp only
  rw [derivationToProd_lie]
  refine Prod.ext ((ofProd c).symm.injective ?_) rfl
  rw [Equiv.symm_apply_apply, ← coe_ofProdLinearEquiv_symm, map_sub, map_add, map_smul, map_smul]
  have hx := (Equiv.apply_symm_apply (ofProd c) (derivationToProd c D hD x).fst).symm
  have hy := (Equiv.apply_symm_apply (ofProd c) (derivationToProd c D hD y).fst).symm
  conv_lhs =>
    rw [hx, hy, bracket_ofTwoCocycle, derivation_ofProd, derivation_ofProd]
  simp [trivial_lie_zero, sub_eq_add_neg]

/-- The inclusion of `ofTwoCocycle c` into `derivationExtension c D hD` is injective. -/
theorem toDerivationExtension_injective :
    Function.Injective (toDerivationExtension c D hD) :=
  SemiDirectSum.inl_injective (derivation c D hD).lineHom

/-- The range of `toDerivationExtension` is the kernel of `derivationProj`. -/
theorem range_toDerivationExtension_eq_ker_derivationProj :
    (toDerivationExtension c D hD).range.toSubmodule =
      (derivationProj c D hD).ker.toSubmodule :=
  SetLike.ext fun x ↦ SetLike.ext_iff.mp
    (IsExtension.exact (i := SemiDirectSum.inl _) (p := SemiDirectSum.projr _)) x

/-- Every element of `derivationExtension c D hD` is `x + t • d` for `x ∈ ofTwoCocycle c`,
`t ∈ R`. -/
theorem exists_eq_add_smul_derivationElement (y : derivationExtension c D hD) :
    ∃ (x : ofTwoCocycle c) (t : R),
      y = toDerivationExtension c D hD x + t • derivationElement c D hD :=
  LieDerivation.exists_eq_add_smul_inr_one (derivation c D hD) y

/-- The adjoined derivation element acts on `ofTwoCocycle c` by `derivation c D hD`. -/
theorem lie_derivationElement_toDerivationExtension (x : ofTwoCocycle c) :
    ⁅derivationElement c D hD, toDerivationExtension c D hD x⁆ =
      toDerivationExtension c D hD (derivation c D hD x) :=
  LieDerivation.lie_inr_lineHom_one_inl (derivation c D hD) x

/-- Universal mapping-out property of `derivationExtension c D hD`: extend a Lie algebra
homomorphism `f : ofTwoCocycle c →ₗ⁅R⁆ L'` by sending `derivationElement c D hD` to `z`,
provided `⁅z, f x⁆ = f (derivation c D hD x)` for all `x`. -/
def derivationExtensionLift {L' : Type*} [LieRing L'] [LieAlgebra R L']
    (f : ofTwoCocycle c →ₗ⁅R⁆ L') (z : L')
    (hz : ∀ x, ⁅z, f x⁆ = f (derivation c D hD x)) :
    derivationExtension c D hD →ₗ⁅R⁆ L' :=
  LieDerivation.lineHomLift (derivation c D hD) f z hz

@[simp]
theorem derivationExtensionLift_toDerivationExtension {L' : Type*} [LieRing L'] [LieAlgebra R L']
    (f : ofTwoCocycle c →ₗ⁅R⁆ L') (z : L')
    (hz : ∀ x, ⁅z, f x⁆ = f (derivation c D hD x)) (x : ofTwoCocycle c) :
    derivationExtensionLift c D hD f z hz (toDerivationExtension c D hD x) = f x :=
  LieDerivation.lineHomLift_inl (derivation c D hD) f z hz x

@[simp]
theorem derivationExtensionLift_derivationElement {L' : Type*} [LieRing L'] [LieAlgebra R L']
    (f : ofTwoCocycle c →ₗ⁅R⁆ L') (z : L')
    (hz : ∀ x, ⁅z, f x⁆ = f (derivation c D hD x)) :
    derivationExtensionLift c D hD f z hz (derivationElement c D hD) = z :=
  LieDerivation.lineHomLift_inr_one (derivation c D hD) f z hz

/-- Uniqueness of maps out of `derivationExtension c D hD`: two Lie homomorphisms agreeing
on `ofTwoCocycle c` (via `toDerivationExtension`) and on `derivationElement` are equal. -/
theorem derivationExtension_hom_ext {L' : Type*} [LieRing L'] [LieAlgebra R L']
    {g₁ g₂ : derivationExtension c D hD →ₗ⁅R⁆ L'}
    (hbase : ∀ x, g₁ (toDerivationExtension c D hD x) = g₂ (toDerivationExtension c D hD x))
    (hderiv : g₁ (derivationElement c D hD) = g₂ (derivationElement c D hD)) :
    g₁ = g₂ :=
  LieDerivation.lineHom_ext hbase hderiv

section SmulDerivation

variable (c' : twoCocycle R L M)
  (hD' : ∀ x y, (c' : twoCochain R L M) (D x) y + (c' : twoCochain R L M) x (D y) = 0)

/-- Rescaling a 2-cocycle by `r` lifts `smulMap` to a Lie homomorphism between derivation-extended
central extensions. -/
def smulMapDerivationHom (r : R) (hc : c' = r • c) :
    derivationExtension c D hD →ₗ⁅R⁆ derivationExtension c' D hD' :=
  LieDerivation.liftLineHom (derivation c D hD) (derivation c' D hD')
    (smulMap c c' r hc) fun x ↦ by
      obtain ⟨⟨u, m⟩, rfl⟩ := (ofProd c).surjective x; simp

@[simp]
theorem derivationToProd_smulMapDerivationHom (r : R) (hc : c' = r • c)
    (x : derivationExtension c D hD) :
    derivationToProd c' D hD' (smulMapDerivationHom c D hD c' hD' r hc x) =
      (smulMap c c' r hc (derivationToProd c D hD x).fst,
        (derivationToProd c D hD x).snd) :=
  Prod.ext (LieDerivation.liftLineHom_left _ _ _ _ x)
    (LieDerivation.liftLineHom_right _ _ _ _ x)

/-- `smulMapDerivationHom` restricts to `smulMap` on `ofTwoCocycle c`. -/
@[simp]
theorem smulMapDerivationHom_toDerivationExtension (r : R) (hc : c' = r • c)
    (x : ofTwoCocycle c) :
    smulMapDerivationHom c D hD c' hD' r hc (toDerivationExtension c D hD x) =
      toDerivationExtension c' D hD' (smulMap c c' r hc x) :=
  LieDerivation.liftLineHom_inl _ _ _ _ x

/-- `smulMapDerivationHom` preserves the adjoined derivation element `d`. -/
@[simp]
theorem smulMapDerivationHom_derivationElement (r : R) (hc : c' = r • c) :
    smulMapDerivationHom c D hD c' hD' r hc (derivationElement c D hD) =
      derivationElement c' D hD' :=
  LieDerivation.liftLineHom_inr _ _ _ _ 1

/-- `smulMapDerivationHom` preserves the derivation projection. -/
@[simp]
theorem derivationProj_smulMapDerivationHom (r : R) (hc : c' = r • c)
    (x : derivationExtension c D hD) :
    derivationProj c' D hD' (smulMapDerivationHom c D hD c' hD' r hc x) =
      derivationProj c D hD x :=
  LieDerivation.liftLineHom_right _ _ _ _ x

/-- Rescaling a 2-cocycle by a unit `u` lifts `smulMapEquiv` to a Lie isomorphism between
derivation-extended central extensions. -/
def smulMapDerivationEquiv (u : Rˣ) (hc : c' = (u : R) • c) :
    derivationExtension c D hD ≃ₗ⁅R⁆ derivationExtension c' D hD' :=
  LieDerivation.liftLineEquiv (derivation c D hD) (derivation c' D hD')
    (smulMapEquiv c c' u hc) fun x ↦ by
      obtain ⟨⟨v, m⟩, rfl⟩ := (ofProd c).surjective x; simp

@[simp]
theorem toLieHom_smulMapDerivationEquiv (u : Rˣ) (hc : c' = (u : R) • c) :
    (smulMapDerivationEquiv c D hD c' hD' u hc).toLieHom =
      smulMapDerivationHom c D hD c' hD' (u : R) hc := by
  rw [smulMapDerivationEquiv, LieDerivation.toLieHom_liftLineEquiv]
  ext x <;> simp [smulMapDerivationHom]

@[simp]
theorem derivationToProd_smulMapDerivationEquiv (u : Rˣ) (hc : c' = (u : R) • c)
    (x : derivationExtension c D hD) :
    derivationToProd c' D hD' (smulMapDerivationEquiv c D hD c' hD' u hc x) =
      (smulMapEquiv c c' u hc (derivationToProd c D hD x).fst,
        (derivationToProd c D hD x).snd) := by
  rw [← LieEquiv.coe_toLieHom, toLieHom_smulMapDerivationEquiv,
    derivationToProd_smulMapDerivationHom, ← toLieHom_smulMapEquiv, LieEquiv.coe_toLieHom]

/-- The inverse of `smulMapDerivationEquiv` is the transport by the reciprocal unit `u⁻¹`. -/
theorem smulMapDerivationEquiv_symm (u : Rˣ) (hc : c' = (u : R) • c) :
    (smulMapDerivationEquiv c D hD c' hD' u hc).symm =
      smulMapDerivationEquiv c' D hD' c hD u⁻¹
        (by rw [hc, smul_smul, Units.inv_mul, one_smul]) := by
  refine LieEquiv.ext fun x ↦ (LieEquiv.symm_apply_eq _).mpr ?_
  apply (derivationToProd c' D hD').injective
  rw [derivationToProd_smulMapDerivationEquiv, derivationToProd_smulMapDerivationEquiv,
    ← smulMapEquiv_symm c c' u hc, LieEquiv.apply_symm_apply, Prod.mk.eta]

@[simp]
theorem smulMapDerivationEquiv_derivationElement (u : Rˣ) (hc : c' = (u : R) • c) :
    smulMapDerivationEquiv c D hD c' hD' u hc (derivationElement c D hD) =
      derivationElement c' D hD' := by
  rw [← LieEquiv.coe_toLieHom, toLieHom_smulMapDerivationEquiv,
    smulMapDerivationHom_derivationElement]

@[simp]
theorem derivationProj_smulMapDerivationEquiv (u : Rˣ) (hc : c' = (u : R) • c)
    (x : derivationExtension c D hD) :
    derivationProj c' D hD' (smulMapDerivationEquiv c D hD c' hD' u hc x) =
      derivationProj c D hD x :=
  LieDerivation.liftLineEquiv_right _ _ _ _ x

@[simp]
theorem smulMapDerivationEquiv_symm_derivationElement (u : Rˣ) (hc : c' = (u : R) • c) :
    (smulMapDerivationEquiv c D hD c' hD' u hc).symm (derivationElement c' D hD') =
      derivationElement c D hD := by
  rw [smulMapDerivationEquiv_symm, smulMapDerivationEquiv_derivationElement]

@[simp]
theorem derivationProj_smulMapDerivationEquiv_symm (u : Rˣ) (hc : c' = (u : R) • c)
    (x : derivationExtension c' D hD') :
    derivationProj c D hD ((smulMapDerivationEquiv c D hD c' hD' u hc).symm x) =
      derivationProj c' D hD' x :=
  LieDerivation.liftLineEquiv_symm_right _ _ _ _ x

end SmulDerivation

end DerivationExtension

end Trivial

end ofTwoCocycle

namespace Extension

section OfSurjective

/-- Bundle a surjective Lie algebra homomorphism `f : L →ₗ⁅R⁆ M` as an `Extension R f.ker M`
with middle algebra `L`. -/
abbrev ofSurjective {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing M] [LieAlgebra R M] (f : L →ₗ⁅R⁆ M) (hf : Function.Surjective f) :
    Extension R f.ker M :=
  ⟨L, inferInstance, inferInstance, f.ker.incl, f, isExtension_of_surjective f hf⟩

theorem ofSurjective_L {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing M] [LieAlgebra R M] (f : L →ₗ⁅R⁆ M) (hf : Function.Surjective f) :
    (ofSurjective f hf).L = L :=
  (rfl)

@[simp]
theorem ofSurjective_incl {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing M] [LieAlgebra R M] (f : L →ₗ⁅R⁆ M) (hf : Function.Surjective f) :
    (ofSurjective f hf).incl = f.ker.incl :=
  (rfl)

@[simp]
theorem ofSurjective_proj {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing M] [LieAlgebra R M] (f : L →ₗ⁅R⁆ M) (hf : Function.Surjective f) :
    (ofSurjective f hf).proj = f :=
  (rfl)

theorem ofSurjective_incl_apply {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing M] [LieAlgebra R M] (f : L →ₗ⁅R⁆ M) (hf : Function.Surjective f) (x : f.ker) :
    (ofSurjective f hf).incl x = (x : L) :=
  (rfl)

theorem ofSurjective_proj_apply {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing M] [LieAlgebra R M] (f : L →ₗ⁅R⁆ M) (hf : Function.Surjective f) (x : L) :
    (ofSurjective f hf).proj x = f x :=
  (rfl)

end OfSurjective

noncomputable section

open Function

variable {M : Type*} [LieRing M] [LieAlgebra R M] (E : Extension R M L)

/-- The kernel equivalence is the inclusion on underlying elements. -/
@[simp]
theorem coe_toKer (m : M) : (E.toKer m : E.L) = E.incl m := (rfl)

/-- Inverting the kernel equivalence recovers the underlying element by inclusion. -/
@[simp]
theorem incl_toKer_symm (v : E.proj.ker) : E.incl (E.toKer.symm v) = v := by
  rw [← coe_toKer, LieEquiv.apply_symm_apply]

variable {s : L →ₗ[R] E.L} (hs : LeftInverse E.proj s)

/-- The kernel coordinate relative to a linear section, namely `x - s (proj x)`. -/
def splittingCoordinate : E.L →ₗ[R] M :=
  E.toKer.symm.toLinearMap.comp
    ((LinearMap.id - s.comp E.proj.toLinearMap).codRestrict E.proj.ker.toSubmodule
      (fun x ↦ by simp [hs.eq]))

/-- Evaluate the kernel coordinate by inverting the kernel equivalence on the difference
from the section. -/
theorem splittingCoordinate_apply (x : E.L) :
    E.splittingCoordinate hs x =
      E.toKer.symm ⟨x - s (E.proj x), by simp [hs.eq]⟩ := by
  -- Evaluation of the composite and its codomain restriction gives this kernel element.
  rfl

/-- Including the kernel coordinate gives the difference from the section. -/
@[simp]
theorem incl_splittingCoordinate (x : E.L) :
    E.incl (E.splittingCoordinate hs x) = x - s (E.proj x) := by
  rw [splittingCoordinate_apply, incl_toKer_symm]

/-- The kernel coordinate vanishes on the section. -/
@[simp]
theorem splittingCoordinate_section (x : L) : E.splittingCoordinate hs (s x) = 0 := by
  apply E.incl_injective
  simp [hs x]

/-- The kernel coordinate is a retraction of the inclusion. -/
@[simp]
theorem splittingCoordinate_incl (m : M) : E.splittingCoordinate hs (E.incl m) = m := by
  apply E.incl_injective
  simp

variable [IsLieAbelian M]

/-- Including the native cocycle gives the defect of the section from preserving brackets. -/
theorem incl_twoCocycleOf (x y : L) :
    letI := E.ringModuleOf
    letI := E.lieModuleOf
    E.incl ((E.twoCocycleOf hs : L →ₗ[R] L →ₗ[R] M) x y) = ⁅s x, s y⁆ - s ⁅x, y⁆ := by
  -- Mathlib's native cocycle is the kernel-valued bracket defect composed with `toKer.symm`.
  simp only [twoCocycleOf_coe_coe, LinearMap.compr₂_apply, LinearEquiv.coe_coe,
    LieEquiv.coe_toLinearEquiv, incl_toKer_symm]
  -- The underlying value of Mathlib's private `twoCocycleAux` is this bracket defect.
  rfl

/-- The induced quotient action is computed by the bracket with the lift along any linear
section. -/
theorem incl_lie (hs : LeftInverse E.proj s) (x : L) (m : M) :
    letI := E.ringModuleOf
    E.incl ⁅x, m⁆ = ⁅s x, E.incl m⁆ := by
  let := E.ringModuleOf
  have h := E.ringModuleOf_bracket_proj m (s x)
  rw [hs x] at h
  rw [h, incl_toKer_symm, LieSubmodule.coe_bracket, lie_toKer_apply]

/-- A split extension with abelian kernel is isomorphic to the model of its native cocycle.
The coordinates are `s x + incl m`; the section itself need not preserve brackets. -/
def ofTwoCocycleEquiv :
    letI := E.ringModuleOf
    letI := E.lieModuleOf
    LieAlgebra.ofTwoCocycle (E.twoCocycleOf hs) ≃ₗ⁅R⁆ E.L := by
  letI := E.ringModuleOf
  letI := E.lieModuleOf
  let c := E.twoCocycleOf hs
  exact
    { toFun v := s ((ofProd c).symm v).1 + E.incl ((ofProd c).symm v).2
      invFun x := ofProd c (E.proj x, E.splittingCoordinate hs x)
      map_add' _ _ := by simp; abel
      map_smul' _ _ := by simp [smul_add]
      left_inv v := by
        apply (ofProd c).symm.injective
        simp [hs.eq]
      right_inv x := by simp
      map_lie' {v w} := by
        simp only [bracket_ofTwoCocycle, c, Equiv.symm_apply_apply, map_sub, map_add]
        rw [E.incl_twoCocycleOf hs, E.incl_lie hs, E.incl_lie hs]
        simp only [lie_add, add_lie, ← LieHom.map_lie, trivial_lie_zero M M, map_zero,
          add_zero]
        rw [← lie_skew (s ((ofProd c).symm w).1) (E.incl ((ofProd c).symm v).2)]
        abel }

/-- The comparison sends product coordinates to the section plus the inclusion. -/
@[simp]
theorem ofTwoCocycleEquiv_ofProd (x : L) (m : M) :
    letI := E.ringModuleOf
    letI := E.lieModuleOf
    E.ofTwoCocycleEquiv hs (ofProd (E.twoCocycleOf hs) (x, m)) = s x + E.incl m := (rfl)

/-- The inverse comparison consists of the projection and the kernel coordinate. -/
@[simp]
theorem ofTwoCocycleEquiv_symm_apply (x : E.L) :
    letI := E.ringModuleOf
    letI := E.lieModuleOf
    (E.ofTwoCocycleEquiv hs).symm x =
      ofProd (E.twoCocycleOf hs) (E.proj x, E.splittingCoordinate hs x) := (rfl)

/-- The comparison is over the identity on the quotient. -/
@[simp]
theorem proj_ofTwoCocycleEquiv :
    letI := E.ringModuleOf
    letI := E.lieModuleOf
    ∀ v, E.proj (E.ofTwoCocycleEquiv hs v) = ofTwoCocycle.proj (E.twoCocycleOf hs) v := by
  let := E.ringModuleOf
  let := E.lieModuleOf
  intro v
  obtain ⟨⟨x, m⟩, rfl⟩ := (ofProd (E.twoCocycleOf hs)).surjective v
  simp [hs x]

/-- The native cocycle is the kernel coordinate of the bracket of section elements. -/
theorem twoCocycleOf_eq_splittingCoordinate (x y : L) :
    letI := E.ringModuleOf
    letI := E.lieModuleOf
    (E.twoCocycleOf hs : L →ₗ[R] L →ₗ[R] M) x y =
      E.splittingCoordinate hs ⁅s x, s y⁆ := by
  apply E.incl_injective
  simp [hs.eq, LieHom.map_lie]

end

end Extension

end LieAlgebra

/-! ### The central element of an extension by `R` -/

namespace LieAlgebra.ofTwoCocycle

variable (c : twoCocycle R L (TrivialLieModule R L R))

/-- The central element `K = (0, 1)` of the central extension of a Lie algebra by `R` defined by a
2-cocycle `c` with trivial coefficients, such as the residue cocycle of formal or of polynomial
currents. -/
def centralElement : ofTwoCocycle c :=
  ofProd c (0, (TrivialLieModule.equiv R L R).symm 1)

/-- The coordinates of `K` are `(0, 1)`. -/
@[simp]
theorem ofProd_symm_centralElement :
    (ofProd c).symm (centralElement c) = (0, (TrivialLieModule.equiv R L R).symm 1) := by
  rw [centralElement, Equiv.symm_apply_apply]

/-- The element `K` is central. -/
theorem centralElement_mem_center : centralElement c ∈ center R (ofTwoCocycle c) :=
  (LieModule.mem_maxTrivSubmodule R _ _ _).2 fun v ↦ by
    simp only [centralElement, bracket_ofTwoCocycle, Equiv.symm_apply_apply, lie_zero,
      trivial_lie_zero, map_zero, sub_zero, add_zero]
    exact of_zero c

/-- The element `K` is nonzero over a nontrivial ring. -/
theorem centralElement_ne_zero [Nontrivial R] : centralElement c ≠ 0 := by
  intro h
  have h' := congrArg (fun v ↦ TrivialLieModule.equiv R L R ((ofProd c).symm v).2) h
  simp [centralElement] at h'

/-- Every element of the extension is an element of `L` plus a multiple of `K`. -/
theorem ofProd_eq_add_smul_centralElement (u : L) (z : TrivialLieModule R L R) :
    ofProd c (u, z) = ofProd c (u, 0) + TrivialLieModule.equiv R L R z • centralElement c := by
  apply (ofProd c).symm.injective
  simp only [centralElement, of_symm_add, of_symm_smul, Equiv.symm_apply_apply, Prod.smul_mk,
    smul_zero, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.injEq, true_and]
  apply (TrivialLieModule.equiv R L R).injective
  simp

/-- Scaling a 2-cocycle by `r` sends the canonical central element `K` to `r • K`. -/
@[simp]
theorem smulMap_centralElement (c' : twoCocycle R L (TrivialLieModule R L R)) (r : R)
    (hc : c' = r • c) :
    smulMap c c' r hc (centralElement c) = r • centralElement c' :=
  (ofProd c').symm.injective (by simp)

/-- Scaling a 2-cocycle by a unit `u` sends the canonical central element `K` to `u • K`. -/
@[simp]
theorem smulMapEquiv_centralElement (c' : twoCocycle R L (TrivialLieModule R L R)) (u : Rˣ)
    (hc : c' = (u : R) • c) :
    smulMapEquiv c c' u hc (centralElement c) = (u : R) • centralElement c' :=
  (ofProd c').symm.injective (by simp [Units.smul_def])

/-- The lifted derivation `derivation c D hD` kills the canonical central element `K`. -/
@[simp]
theorem derivation_centralElement (D : LieDerivation R L L)
    (hD : ∀ x y, (c : twoCochain R L (TrivialLieModule R L R)) (D x) y +
      (c : twoCochain R L (TrivialLieModule R L R)) x (D y) = 0) :
    derivation c D hD (centralElement c) = 0 :=
  (ofProd c).symm.injective (by simp)

/-- Scaling a 2-cocycle by a unit `u` acts by `u⁻¹` on `K` under the inverse isomorphism. -/
@[simp]
theorem smulMapEquiv_symm_centralElement (c' : twoCocycle R L (TrivialLieModule R L R)) (u : Rˣ)
    (hc : c' = (u : R) • c) :
    (smulMapEquiv c c' u hc).symm (centralElement c') = (↑u⁻¹ : R) • centralElement c := by
  rw [smulMapEquiv_symm, smulMapEquiv_centralElement]

/-- Elements in the kernel of `(proj c).comp f` differ from `f.ker` by a scalar multiple of a
lift `cG` of `centralElement c`. -/
theorem mem_ker_proj_comp_iff
    {R L G : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing G] [LieAlgebra R G]
    {c : twoCocycle R L (TrivialLieModule R L R)} {f : G →ₗ⁅R⁆ ofTwoCocycle c}
    {cG : G} (hcG_map : f cG = centralElement c) (y : G) :
    y ∈ ((proj c).comp f).ker ↔ ∃ r : R, y - r • cG ∈ f.ker := by
  rw [LieHom.mem_ker, LieHom.comp_apply]
  refine ⟨fun h0 ↦ ⟨TrivialLieModule.equiv R L R ((ofProd c).symm (f y)).snd,
    LieHom.mem_ker.mpr ?_⟩, fun ⟨r, hr⟩ ↦ by
    have hfy : f y = r • centralElement c :=
      sub_eq_zero.mp (by simpa [map_sub, map_smul, hcG_map] using LieHom.mem_ker.mp hr)
    simp [hfy, proj_apply]⟩
  rw [map_sub, map_smul, hcG_map, sub_eq_zero]
  have hd := ofProd_eq_add_smul_centralElement c
    ((ofProd c).symm (f y)).fst ((ofProd c).symm (f y)).snd
  rw [Prod.mk.eta, Equiv.apply_symm_apply, show ((ofProd c).symm (f y)).fst = 0 from by
    rwa [← proj_apply], Prod.mk_zero_zero, of_zero c, zero_add] at hd
  exact hd

/-- Express a lift `cG` of `centralElement c₀` in a perfect Lie algebra as a bracket sum whose
`c₀`-pairing is `1`. -/
theorem exists_bracket_sum_pairing_eq_one
    {R L₀ G : Type*} [CommRing R] [LieRing L₀] [LieAlgebra R L₀] [LieRing G] [LieAlgebra R G]
    {c₀ : twoCocycle R L₀ (TrivialLieModule R L₀ R)} {f : G →ₗ⁅R⁆ ofTwoCocycle c₀}
    (hperf : derivedSeries R G 1 = ⊤) {cG : G} (hcG : f cG = centralElement c₀) :
    ∃ (n : ℕ) (a : Fin n → R) (u v : Fin n → G),
      cG = ∑ k : Fin n, a k • ⁅u k, v k⁆ ∧
      ∑ k : Fin n, a k * TrivialLieModule.equiv R L₀ R
        ((c₀ : twoCochain R L₀ _) (proj c₀ (f (u k)))
          (proj c₀ (f (v k)))) = 1 := by
  obtain ⟨n, a, g, hg⟩ := Submodule.mem_span_set'.mp
    (TauCeti.LieAlgebra.mem_span_lie_of_derivedSeries_one_eq_top hperf cG)
  choose u v huv using fun k : Fin n ↦ (g k).property
  have hsum : cG = ∑ k : Fin n, a k • ⁅u k, v k⁆ := by
    rw [← hg]; exact Finset.sum_congr rfl fun k _ ↦ by rw [huv k]
  let χ : ofTwoCocycle c₀ →ₗ[R] R := (TrivialLieModule.equiv R L₀ R).toLinearMap ∘ₗ
    LinearMap.snd R L₀ (TrivialLieModule R L₀ R) ∘ₗ
    (ofProdLinearEquiv c₀).symm.toLinearMap
  have hχ_lie (x y : ofTwoCocycle c₀) : χ ⁅x, y⁆ = TrivialLieModule.equiv R L₀ R
      ((c₀ : twoCochain R L₀ _) (proj c₀ x) (proj c₀ y)) := by
    obtain ⟨⟨px, zx⟩, rfl⟩ := (ofProd c₀).surjective x
    obtain ⟨⟨py, zy⟩, rfl⟩ := (ofProd c₀).surjective y
    simp [χ, bracket_ofTwoCocycle, trivial_lie_zero]
  refine ⟨n, a, u, v, hsum, ?_⟩
  have h2 : χ (f cG) = ∑ k : Fin n, a k * TrivialLieModule.equiv R L₀ R
      ((c₀ : twoCochain R L₀ _) (proj c₀ (f (u k)))
        (proj c₀ (f (v k)))) := by
    simp only [hsum, map_sum, map_smul, smul_eq_mul, LieHom.map_lie, hχ_lie]
  simpa [χ, hcG] using h2.symm

section DerivationCentral

attribute [local instance 100] LieRing.ofAssociativeRing

variable (D : LieDerivation R L L)
  (hD : ∀ x y, (c : twoCochain R L (TrivialLieModule R L R)) (D x) y +
    (c : twoCochain R L (TrivialLieModule R L R)) x (D y) = 0)

/-- The adjoined derivation element commutes with `K`. -/
@[simp]
theorem lie_derivationElement_centralElement :
    ⁅derivationElement c D hD, toDerivationExtension c D hD (centralElement c)⁆ = 0 :=
  LieDerivation.lie_inr_lineHom_one_inl_eq_zero (derivation c D hD)
    (derivation_centralElement c D hD)

/-- `K` is central in `derivationExtension c D hD`. -/
theorem toDerivationExtension_centralElement_mem_center :
    toDerivationExtension c D hD (centralElement c) ∈ center R (derivationExtension c D hD) :=
  LieDerivation.inl_lineHom_mem_center (derivation c D hD) (centralElement_mem_center c)
    (derivation_centralElement c D hD)

variable (c' : twoCocycle R L (TrivialLieModule R L R))
  (hD' : ∀ x y, (c' : twoCochain R L (TrivialLieModule R L R)) (D x) y +
    (c' : twoCochain R L (TrivialLieModule R L R)) x (D y) = 0)

/-- `smulMapDerivationHom` scales `K` by `r`. -/
theorem smulMapDerivationHom_centralElement (r : R) (hc : c' = r • c) :
    smulMapDerivationHom c D hD c' hD' r hc (toDerivationExtension c D hD (centralElement c)) =
      r • toDerivationExtension c' D hD' (centralElement c') := by
  rw [smulMapDerivationHom_toDerivationExtension, smulMap_centralElement, map_smul]

/-- `smulMapDerivationEquiv` scales `K` by `u`. -/
@[simp]
theorem smulMapDerivationEquiv_centralElement (u : Rˣ) (hc : c' = (u : R) • c) :
    smulMapDerivationEquiv c D hD c' hD' u hc
        (toDerivationExtension c D hD (centralElement c)) =
      (u : R) • toDerivationExtension c' D hD' (centralElement c') := by
  rw [← LieEquiv.coe_toLieHom, toLieHom_smulMapDerivationEquiv,
    smulMapDerivationHom_centralElement]

/-- The inverse of `smulMapDerivationEquiv` scales `K` by `u⁻¹`. -/
@[simp]
theorem smulMapDerivationEquiv_symm_centralElement (u : Rˣ) (hc : c' = (u : R) • c) :
    (smulMapDerivationEquiv c D hD c' hD' u hc).symm
        (toDerivationExtension c' D hD' (centralElement c')) =
      (↑u⁻¹ : R) • toDerivationExtension c D hD (centralElement c) := by
  rw [smulMapDerivationEquiv_symm, smulMapDerivationEquiv_centralElement]

end DerivationCentral

end LieAlgebra.ofTwoCocycle
