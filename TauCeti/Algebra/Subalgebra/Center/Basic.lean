/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Subalgebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Prod
public import Mathlib.Algebra.Central.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Noetherian.Basic

import Mathlib.Algebra.Algebra.Subalgebra.Tower

/-!
# Transporting and decomposing the center of an algebra

Constructions on `Subalgebra.center` that Mathlib states only as an equality of subalgebras,
and that are needed whenever a structure theorem presents an algebra up to an algebra equivalence,
together with the criterion for a commutative algebra to be central and the ring of scalars a
central subalgebra provides. Transport of the center along an algebra equivalence is Mathlib's
`Subalgebra.centerCongr`.

* `Subalgebra.centerEquivSelf` identifies the center of a commutative algebra with
  the whole algebra.
* `Subalgebra.map_center_val` identifies the center of a subalgebra with its intersection
  with its centralizer in the ambient algebra.
* `TauCeti.bijective_algebraMap_center_of_bijective`: an algebra whose structure map is bijective
  has the same property for its center.
* `TauCeti.centerPiAlgEquiv` splits the center of a product of algebras as the product of the
  centers, upgrading Mathlib's `Subalgebra.center_pi` from an equality of subalgebras of
  `Π i, S i` to an algebra equivalence with `Π i, Subalgebra.center R (S i)`.
  `TauCeti.centerProdAlgEquiv` is the same splitting for a binary product `A × B`, upgrading
  `Subalgebra.center_prod`.
* `TauCeti.centerAlgEquivOfIsCentral` identifies the center of a central algebra with its base
  semiring when the scalar action is faithful. Its dimension is therefore one
  (`TauCeti.finrank_center_of_isCentral`), and over any `k` below the base `Z` the center has
  the dimension of `Z` (`TauCeti.finrank_center_eq_of_isCentral`). For a
  product of two such algebras the center is the split algebra `K × K`
  (`TauCeti.centerProdAlgEquivOfIsCentral`).
* `TauCeti.isCentral_iff_surjective_algebraMap` records that a commutative algebra is central
  exactly when its structure map is surjective, the precise sense in which centrality is a strong
  condition on a field extension.
* `Subalgebra.centerAlgebra` gives the whole center its canonical scalar action by inclusion,
  and `Subalgebra.centerAlgebraIsCentral` records that the resulting algebra is central.
  `Subalgebra.finite_centerAlgebra_of_finite` transfers module finiteness from the original base
  ring to the center. Through Mathlib's `Subalgebra.toAlgebra`, this instance also makes every
  subalgebra of the center a ring of scalars for the ambient algebra, so that finiteness and
  integrality over it can be stated.
  `Subalgebra.finite_over_center_of_finite` transfers module finiteness from a central
  subalgebra to the center. `Subalgebra.finite_center_of_isNoetherian` makes the center finite
  over that subalgebra when the ambient algebra is Noetherian as a module; together with
  `Subalgebra.isNoetherianRing_center_of_finite`, this supplies a Noetherian center for
  applications of the generalized Krull intersection theorem.
* `Subalgebra.instFieldCenter` makes the center of a division algebra a field, transferring
  Mathlib's field structure on `Subring.center`.
* `Subalgebra.finiteType_center_of_finite` proves that the center is finite type over a
  Noetherian base when the ambient algebra is module-finite over a finite-type central
  subalgebra. `Subalgebra.finite_over_center_and_finiteType_center_of_finite` combines this
  with finiteness of the ambient algebra over the whole center, and
  `Subalgebra.finite_over_center_and_finiteType_center_of_range` allows the finite-type
  subalgebra to be supplied through its range.
-/

public section

namespace Subalgebra

section Commutative

variable (R A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The center of a commutative algebra is canonically equivalent to the whole algebra. -/
def centerEquivSelf : center R A ≃ₐ[R] A :=
  (equivOfEq _ _ (center_eq_top R A)).trans topEquiv

/-- The center equivalence is the canonical subtype inclusion. -/
@[simp]
theorem centerEquivSelf_apply (a : center R A) : centerEquivSelf R A a = (a : A) := by
  simp [centerEquivSelf, equivOfEq_apply, topEquiv_apply]

/-- Coercing the inverse center equivalence returns the original element. -/
@[simp]
theorem coe_centerEquivSelf_symm_apply (a : A) :
    ((centerEquivSelf R A).symm a : A) = a := by
  rw [← centerEquivSelf_apply R A]
  exact (centerEquivSelf R A).apply_symm_apply a

end Commutative

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- The center of a subalgebra, included in the ambient algebra, consists of its elements
which centralize the whole subalgebra. -/
@[simp]
theorem map_center_val (B : Subalgebra R A) :
    (center R B).map B.val = B ⊓ centralizer R (B : Set A) := by
  ext x
  simp [mem_center_iff, mem_centralizer_iff, Subtype.ext_iff, and_comm]

/-- The center of an algebra acts on the algebra by its inclusion. The scalar action is the one
every subalgebra already has on the ambient algebra, so Mathlib's scalar-tower instances for
subalgebras apply to it. -/
instance centerAlgebra : Algebra (center R A) A where
  algebraMap := (center R A).val.toRingHom
  commutes' z a := (mem_center_iff.mp z.property a).symm
  smul_def' _ _ := rfl

/-- The structure map from the center to an algebra is inclusion. -/
@[simp]
theorem centerAlgebra_algebraMap_apply (z : center R A) :
    algebraMap (center R A) A z = z := rfl

/-- The structure map from the center is the inclusion homomorphism. -/
theorem centerAlgebra_algebraMap :
    algebraMap (center R A) A = (center R A).val.toRingHom :=
  rfl

/-- Every algebra is central when regarded as an algebra over its full center. -/
instance centerAlgebraIsCentral : Algebra.IsCentral (center R A) A :=
  ⟨fun x hx ↦ Algebra.mem_bot.mpr ⟨⟨x, hx⟩, rfl⟩⟩

/-- An algebra finite as a module over its original base ring remains finite as a module over its
center. -/
theorem finite_centerAlgebra_of_finite [Module.Finite R A] : Module.Finite (center R A) A :=
  Module.Finite.of_restrictScalars_finite R (center R A) A

section CentralSubalgebra

/-! A subalgebra `S` of the center acts on the ambient algebra through Mathlib's
`Subalgebra.toAlgebra` instance, applied to the instance `Subalgebra.centerAlgebra`. -/

variable (S : Subalgebra R (center R A))

/-- Finiteness over a central subalgebra implies finiteness over the whole center. -/
theorem finite_over_center_of_finite [Module.Finite S A] :
    Module.Finite (center R A) A :=
  Module.Finite.of_restrictScalars_finite S (center R A) A

/-- If an algebra is Noetherian as a module over a central subalgebra, its center is
finite over that subalgebra. -/
theorem finite_center_of_isNoetherian [IsNoetherian S A] :
    Module.Finite S (center R A) :=
  -- The structure map of `Subalgebra.centerAlgebra` is the inclusion of the center.
  have : IsNoetherian S (center R A) := isNoetherian_of_injective
    (IsScalarTower.toAlgHom S (center R A) A).toLinearMap Subtype.val_injective
  inferInstance

end CentralSubalgebra

/-- A finite algebra over a Noetherian central subalgebra has Noetherian center. -/
theorem isNoetherianRing_center_of_finite {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (S : Subalgebra R (center R A)) [IsNoetherianRing S] [Module.Finite S A] :
    IsNoetherianRing (center R A) :=
  have := finite_center_of_isNoetherian S
  IsNoetherianRing.of_finite S (center R A)

/-- The center of a division algebra is a field. Mathlib states this only for `Subring.center`
(`Subring.instField`); the two centers have the same underlying ring, so the field structure
transfers unchanged. -/
instance instFieldCenter {R D : Type*} [CommSemiring R] [DivisionRing D] [Algebra R D] :
    Field (center R D) :=
  inferInstanceAs (Field (Subring.center D))

/-- A module-finite algebra over a finite-type central subalgebra has finite-type center. -/
theorem finiteType_center_of_finite {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (S : Subalgebra R (center R A)) [IsNoetherianRing R] [Algebra.FiniteType R S]
    [Module.Finite S A] : Algebra.FiniteType R (center R A) := by
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  let : IsNoetherian S A := isNoetherian_of_isNoetherianRing_of_finite S A
  have : Module.Finite S (center R A) := finite_center_of_isNoetherian S
  exact Algebra.FiniteType.trans (S := S) inferInstance inferInstance

/-- A module-finite algebra over a finite-type central subalgebra is module-finite over its
center, whose algebra over the base is also finite type. -/
theorem finite_over_center_and_finiteType_center_of_finite {R A : Type*}
    [CommRing R] [Ring A] [Algebra R A]
    (S : Subalgebra R (center R A)) [IsNoetherianRing R] [Algebra.FiniteType R S]
    [Module.Finite S A] :
    Module.Finite (center R A) A ∧ Algebra.FiniteType R (center R A) :=
  ⟨finite_over_center_of_finite S, finiteType_center_of_finite S⟩

universe w

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {B : Type w} [CommRing B] [Algebra R B]

/-- Finiteness over the range of a finite-type algebra in the centre gives both finiteness
conclusions over the full centre. The domain need not be a unital subalgebra of any larger
categorical centre: this permits restriction to finitely many active Bernstein blocks. -/
theorem finite_over_center_and_finiteType_center_of_range [IsNoetherianRing R]
    (φ : B →ₐ[R] center R A) [Algebra.FiniteType R B] [Module.Finite φ.range A] :
    Module.Finite (center R A) A ∧ Algebra.FiniteType R (center R A) := by
  have : Algebra.FiniteType R φ.range :=
    Algebra.FiniteType.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  exact finite_over_center_and_finiteType_center_of_finite φ.range

end Subalgebra

namespace TauCeti

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

/-- If the structure map of an algebra is bijective, so is the structure map into its center. -/
theorem bijective_algebraMap_center_of_bijective (h : Function.Bijective (algebraMap R A)) :
    Function.Bijective (algebraMap R (Subalgebra.center R A)) :=
  ⟨fun _ _ hab => h.1 (congrArg Subtype.val hab), fun z =>
    (h.2 z).imp fun _ hc => Subtype.ext hc⟩

section Pi

variable {ι : Type*} {S : ι → Type*} [∀ i, Semiring (S i)] [∀ i, Algebra R (S i)]

/-- The center of a product of algebras is the product of their centers. -/
def centerPiAlgEquiv :
    Subalgebra.center R (Π i, S i) ≃ₐ[R] Π i, Subalgebra.center R (S i) :=
  have mem_iff : ∀ x : Π i, S i,
      x ∈ Subalgebra.center R (Π i, S i) ↔ ∀ i, x i ∈ Subalgebra.center R (S i) := fun _ => by
    rw [Subalgebra.center_pi]; simp
  { toFun := fun x i => ⟨x.val i, (mem_iff _).mp x.property i⟩
    invFun := fun y => ⟨fun i => (y i).val, (mem_iff _).mpr fun i => (y i).property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

-- This and `centerPiAlgEquiv_symm_apply_coe` are the defining equations of `centerPiAlgEquiv`:
-- its `toFun` is literally `fun x i => ⟨x.1 i, _⟩` and its `invFun` is `fun y => ⟨fun i => (y i).1,
-- _⟩`, so both sides differ only by the subtype coercion and hold by `rfl`.  The definition is
-- deliberately not `@[expose]`d, so the pre-bump `simp [centerPiAlgEquiv]` has nothing to unfold;
-- the parentheses in `(rfl)` keep the definitional step inside this module, leaving these two
-- lemmas as the whole interface for importers.
@[simp]
theorem centerPiAlgEquiv_apply_coe (x : Subalgebra.center R (Π i, S i)) (i : ι) :
    (centerPiAlgEquiv x i : S i) = (x : Π i, S i) i := (rfl)

/-- The inverse of `centerPiAlgEquiv` assembles a tuple of central elements componentwise. -/
@[simp]
theorem centerPiAlgEquiv_symm_apply_coe (y : Π i, Subalgebra.center R (S i)) (i : ι) :
    (centerPiAlgEquiv.symm y : Π i, S i) i = (y i : S i) := (rfl)

end Pi

section Prod

/-- The center of a product of two algebras is the product of their centers. -/
def centerProdAlgEquiv :
    Subalgebra.center R (A × B) ≃ₐ[R] Subalgebra.center R A × Subalgebra.center R B :=
  (Subalgebra.equivOfEq _ _ Subalgebra.center_prod).trans
    (AlgEquiv.ofCommutes (e := Subsemiring.prodEquiv (Subalgebra.center R A).toSubsemiring
      (Subalgebra.center R B).toSubsemiring) fun _ => rfl)

-- As for `centerPiAlgEquiv`, these three lemmas are the defining equations of the unexposed
-- `centerProdAlgEquiv`; `(rfl)` keeps the definitional step inside this module.
@[simp]
theorem coe_fst_centerProdAlgEquiv (x : Subalgebra.center R (A × B)) :
    ((centerProdAlgEquiv x).1 : A) = (x : A × B).1 := (rfl)

@[simp]
theorem coe_snd_centerProdAlgEquiv (x : Subalgebra.center R (A × B)) :
    ((centerProdAlgEquiv x).2 : B) = (x : A × B).2 := (rfl)

/-- The inverse of `centerProdAlgEquiv` pairs a central element of each factor. -/
@[simp]
theorem coe_centerProdAlgEquiv_symm (y : Subalgebra.center R A × Subalgebra.center R B) :
    (centerProdAlgEquiv.symm y : A × B) = ((y.1 : A), (y.2 : B)) := (rfl)

end Prod

section IsCentral

variable (K D : Type*) [CommSemiring K] [Semiring D] [Algebra K D]
  [FaithfulSMul K D] [Algebra.IsCentral K D]

/-- The center of a central algebra with faithful scalars is the base semiring. -/
noncomputable def centerAlgEquivOfIsCentral : Subalgebra.center K D ≃ₐ[K] K :=
  (Subalgebra.equivOfEq _ _ (Algebra.IsCentral.center_eq_bot K D)).trans
    (Algebra.botEquivOfInjective (FaithfulSMul.algebraMap_injective K D))

/-- The inverse of `centerAlgEquivOfIsCentral` is the structure map of the algebra. -/
@[simp]
theorem coe_centerAlgEquivOfIsCentral_symm (r : K) :
    ((centerAlgEquivOfIsCentral K D).symm r : D) = algebraMap K D r := by
  simpa using congrArg Subtype.val ((centerAlgEquivOfIsCentral K D).symm.commutes r)

/-- `centerAlgEquivOfIsCentral` sends a central element to the scalar it is the image of. -/
@[simp]
theorem algebraMap_centerAlgEquivOfIsCentral (x : Subalgebra.center K D) :
    algebraMap K D (centerAlgEquivOfIsCentral K D x) = (x : D) := by
  rw [← coe_centerAlgEquivOfIsCentral_symm, AlgEquiv.symm_apply_apply]

/-- A central algebra with faithful scalars has a one-dimensional center. -/
@[simp]
theorem finrank_center_of_isCentral : Module.finrank K (Subalgebra.center K D) = 1 :=
  ((centerAlgEquivOfIsCentral K D).toLinearEquiv.finrank_eq).trans (CommSemiring.finrank_self K)

section Prod

variable (K D₁ D₂ : Type*) [CommSemiring K] [Semiring D₁] [Semiring D₂] [Algebra K D₁]
  [Algebra K D₂] [FaithfulSMul K D₁] [FaithfulSMul K D₂] [Algebra.IsCentral K D₁]
  [Algebra.IsCentral K D₂]

/-- The center of a product of two central algebras with faithful scalars is the split algebra
`K × K`. Its two coordinate idempotents are the units of the two factors. -/
noncomputable def centerProdAlgEquivOfIsCentral : Subalgebra.center K (D₁ × D₂) ≃ₐ[K] K × K :=
  centerProdAlgEquiv.trans
    ((centerAlgEquivOfIsCentral K D₁).prodCongr (centerAlgEquivOfIsCentral K D₂))

/-- The inverse of `centerProdAlgEquivOfIsCentral` applies the structure map in each factor. -/
@[simp]
theorem coe_centerProdAlgEquivOfIsCentral_symm (r : K × K) :
    ((centerProdAlgEquivOfIsCentral K D₁ D₂).symm r : D₁ × D₂) =
      (algebraMap K D₁ r.1, algebraMap K D₂ r.2) := by
  simp [centerProdAlgEquivOfIsCentral]

/-- `centerProdAlgEquivOfIsCentral` sends a central element to the pair of scalars it is the image
of. -/
@[simp]
theorem algebraMap_centerProdAlgEquivOfIsCentral (x : Subalgebra.center K (D₁ × D₂)) :
    (algebraMap K D₁ (centerProdAlgEquivOfIsCentral K D₁ D₂ x).1,
      algebraMap K D₂ (centerProdAlgEquivOfIsCentral K D₁ D₂ x).2) = (x : D₁ × D₂) := by
  rw [← coe_centerProdAlgEquivOfIsCentral_symm, AlgEquiv.symm_apply_apply]

end Prod

end IsCentral

/-- A commutative `K`-algebra is central over `K` exactly when its structure map is surjective: the
center of a commutative algebra is all of it, so demanding that the center be the image of `K`
demands that everything be in the image of `K`.

This is the precise sense in which centrality is a strong condition on a field extension: `L / K` is
central only when `L = K`. -/
theorem isCentral_iff_surjective_algebraMap (K D : Type*) [CommSemiring K] [CommSemiring D]
    [Algebra K D] : Algebra.IsCentral K D ↔ Function.Surjective (algebraMap K D) := by
  refine ⟨fun _ x ↦ ?_, fun h ↦ ⟨fun x _ ↦ ?_⟩⟩
  · obtain ⟨a, ha⟩ := (Algebra.IsCentral.mem_center_iff K).mp
      (Subalgebra.mem_center_iff.mpr fun b ↦ mul_comm b x)
    exact ⟨a, ha.symm⟩
  · obtain ⟨a, rfl⟩ := h x
    exact Algebra.mem_bot.mpr ⟨a, rfl⟩

/-- **Centrality transports along an algebra equivalence between algebras in different
universes.** This is `Algebra.IsCentral.of_algEquiv` with the two algebras allowed to live in
different universes, which that statement does not allow. -/
theorem _root_.Algebra.IsCentral.of_algEquiv' (K : Type*) {D D' : Type*} [CommSemiring K]
    [Semiring D] [Semiring D'] [Algebra K D] [Algebra K D'] [Algebra.IsCentral K D]
    (e : D ≃ₐ[K] D') : Algebra.IsCentral K D' where
  out x hx :=
    have ⟨k, hk⟩ := Algebra.IsCentral.out (K := K)
      ((MulEquivClass.apply_mem_center_iff e.symm).mpr hx)
    ⟨k, by simpa [Algebra.ofId] using congr(e $hk)⟩

/-- A central algebra `B` over `Z` with faithful scalar action has centre `Z`: for any `k` below
`Z`, the centre of `B` over `k` has the dimension of `Z` over `k`. -/
theorem finrank_center_eq_of_isCentral (k : Type*) [CommSemiring k] {B : Type*} [Semiring B]
    [Algebra k B] (Z : Type*) [CommSemiring Z] [Algebra k Z] [Algebra Z B] [IsScalarTower k Z B]
    [FaithfulSMul Z B] [Algebra.IsCentral Z B] :
    Module.finrank k (Subalgebra.center k B) = Module.finrank k Z :=
  ((Subalgebra.equivOfEq _ _ (SetLike.ext fun _ ↦ by
      simp only [Subalgebra.mem_restrictScalars, Subalgebra.mem_center_iff] :
      Subalgebra.center k B = (Subalgebra.center Z B).restrictScalars k)).toLinearEquiv.trans
    ((centerAlgEquivOfIsCentral Z B).toLinearEquiv.restrictScalars k)).finrank_eq

end TauCeti
