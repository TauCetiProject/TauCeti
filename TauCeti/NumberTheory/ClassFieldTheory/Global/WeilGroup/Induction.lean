/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.IntermediateField
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Quasicharacter
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced.Determinant
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations
import TauCeti.FieldTheory.Galois.PrimeDegree
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Hilbert90
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced.Coinduced
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced.Projection

/-!
# Induction of Hecke characters to the relative Weil group

Let `K ⊆ E ⊆ L` be number fields with `L/K` Galois. The relative Weil group `W_{L/E}` is an open
subgroup of index `[E : K]` of `W_{L/K}`, and a continuous character `θ` of the idele class group
`C_E` is a character of `W_{L/E}` through `W_{L/E} → C_E`. This file defines the representation
`Ind_{W_{L/E}}^{W_{L/K}} θ` of `W_{L/K}` and translates the general theory of induced
representations into statements about idele classes. The coefficients are an arbitrary commutative
topological ring, or a topological field where irreducibility is concerned; for `ℂ` the character
`θ` is a Hecke character of `E`.

* Restricting a character of `W_{L/K}` to `W_{L/E}` is composing the character of `C_K` with the
  norm `N_{E/K}`. Hence `Ind(θ) ⊗ χ ≅ Ind((χ ∘ N_{E/K}) θ)`.
* The transfer from `W_{L/K}` to `W_{L/E}` is the inclusion `C_K → C_E`. Hence the determinant of
  `Ind(θ)` is the sign character of the permutation action on `W_{L/K} ⧸ W_{L/E}` times the
  restriction of `θ` to `C_K`.
* If `[E : K]` is `2` or `3`, then `Ind(θ)` is irreducible exactly when `θ` is not of the form
  `χ ∘ N_{E/K}`. A cubic extension `E/K` need not be Galois here. If `E/K` is Galois with a
  nontrivial automorphism `σ`, this says that the Hecke character `θ` is not `σ`-invariant.

## Main definitions

* `TauCeti.ClassFieldTheory.relativeGlobalWeilSubgroup`: the image of `W_{L/E}` in `W_{L/K}`.
* `TauCeti.ClassFieldTheory.relativeGlobalWeilSubgroupCharacter`: the character of this subgroup
  attached to a character of `C_E`.
* `TauCeti.ClassFieldTheory.relativeGlobalWeilInd`: the representation of `W_{L/K}` induced from a
  character of `C_E`.
* `TauCeti.ClassFieldTheory.relativeGlobalWeilIndTwistIso`: its twists by characters of `C_K`.

## Main results

* `TauCeti.ClassFieldTheory.transfer_relativeGlobalWeilSubgroupEquiv_symm`: the transfer from
  `W_{L/K}` to `W_{L/E}` on idele classes.
* `TauCeti.ClassFieldTheory.finrank_relativeGlobalWeilIndV`,
  `TauCeti.ClassFieldTheory.det_relativeGlobalWeilInd_apply`: rank and determinant.
* `TauCeti.ClassFieldTheory.isIrreducible_relativeGlobalWeilInd_iff`,
  `TauCeti.ClassFieldTheory.isIrreducible_relativeGlobalWeilInd_iff_exists_apply_smul_ne`: the
  irreducibility criteria in degrees two and three.

## References

* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations, and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2 (1979), §1 for the Weil group and its transfer, §2.2 for
  induction.
* H. Jacquet, I. Piatetski-Shapiro, J. Shalika, *Automorphic forms on GL(3), II*, Annals of
  Mathematics 109 (1979), 213–258, §14.2, for the irreducible case in degree three.
-/

public section

noncomputable section

open GroupExtension Module NumberField TauCeti.GlobalNumberFields
open scoped AdeleGaloisAction

namespace TauCeti.ClassFieldTheory

variable (K : Type) {E : Type} (L : Type) [Field K] [Field E] [Field L] [NumberField K]
  [NumberField E] [NumberField L] [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
  [IsGalois K L] [IsGalois E L]

/-! ### The subgroup `W_{L/E}` of `W_{L/K}` -/

variable (E) in
/-- The image of `W_{L/E}` in `W_{L/K}`, for `K ⊆ E ⊆ L`. -/
abbrev relativeGlobalWeilSubgroup : Subgroup (RelativeGlobalWeilGroup K L) :=
  (relativeGlobalWeilInclusion K E L :
    RelativeGlobalWeilGroup E L →* RelativeGlobalWeilGroup K L).range

variable (E) in
/-- The image of `W_{L/E}` is open in `W_{L/K}`. -/
theorem isOpen_relativeGlobalWeilSubgroup :
    IsOpen (relativeGlobalWeilSubgroup K E L : Set (RelativeGlobalWeilGroup K L)) :=
  (isOpenEmbedding_relativeGlobalWeilInclusion K E L).isOpen_range

/-- The image of `W_{L/E}` has finite index in `W_{L/K}`, namely `[E : K]`
(`TauCeti.ClassFieldTheory.index_range_relativeGlobalWeilInclusion`). -/
instance finiteIndex_relativeGlobalWeilSubgroup :
    (relativeGlobalWeilSubgroup K E L).FiniteIndex := by
  have := Module.Finite.of_restrictScalars_finite ℚ K E
  exact ⟨index_range_relativeGlobalWeilInclusion K E L ▸ finrank_pos.ne'⟩

/-- The inclusion of `W_{L/E}` in `W_{L/K}` as a topological isomorphism onto its image. -/
def relativeGlobalWeilSubgroupEquiv :
    RelativeGlobalWeilGroup E L ≃ₜ* relativeGlobalWeilSubgroup K E L :=
  (relativeGlobalWeilInclusion K E L).equivRangeOfIsEmbedding
    (isOpenEmbedding_relativeGlobalWeilInclusion K E L).isEmbedding

/-- The isomorphism of `W_{L/E}` with its image is the inclusion in `W_{L/K}`. -/
@[simp]
theorem coe_relativeGlobalWeilSubgroupEquiv (w : RelativeGlobalWeilGroup E L) :
    (relativeGlobalWeilSubgroupEquiv K L w : RelativeGlobalWeilGroup K L) =
      relativeGlobalWeilInclusion K E L w :=
  congrArg Subtype.val ((relativeGlobalWeilInclusion K E L).equivRangeOfIsEmbedding_apply _ w)

section Character

variable {A : Type*} [CommMonoid A] [TopologicalSpace A] [ContinuousMul A]

/-- The character of the image of `W_{L/E}` in `W_{L/K}` attached to a character `θ` of the idele
class group of `E`: the composite of `W_{L/E} → C_E` and `θ`. -/
def relativeGlobalWeilSubgroupCharacter (θ : IdeleClassGroup (𝓞 E) E →ₜ* A) :
    relativeGlobalWeilSubgroup K E L →ₜ* A :=
  (relativeGlobalWeilHomEquiv E L A θ).comp
    (relativeGlobalWeilSubgroupEquiv K L).symm.toContinuousMonoidHom

variable {K L}

/-- The character of the image of `W_{L/E}` attached to `θ` takes the value `θ` of the idele class
of `w` at the image of `w`. -/
@[simp]
theorem relativeGlobalWeilSubgroupCharacter_relativeGlobalWeilSubgroupEquiv
    (θ : IdeleClassGroup (𝓞 E) E →ₜ* A) (w : RelativeGlobalWeilGroup E L) :
    relativeGlobalWeilSubgroupCharacter K L θ (relativeGlobalWeilSubgroupEquiv K L w) =
      θ (relativeGlobalWeilToIdeleClass E L w) := by
  simp [relativeGlobalWeilSubgroupCharacter]

variable (K L) in
/-- A character of `C_E` is determined by the character of the image of `W_{L/E}` attached to it. -/
theorem relativeGlobalWeilSubgroupCharacter_injective : Function.Injective
    (relativeGlobalWeilSubgroupCharacter K L : (IdeleClassGroup (𝓞 E) E →ₜ* A) → _) := by
  refine fun θ θ' h ↦ ContinuousMonoidHom.ext fun c ↦ ?_
  obtain ⟨w, rfl⟩ := relativeGlobalWeilToIdeleClass_surjective E L c
  simpa using DFunLike.congr_fun h (relativeGlobalWeilSubgroupEquiv K L w)

variable (K L) in
/-- The character attached to a product is the product of the characters. -/
theorem relativeGlobalWeilSubgroupCharacter_mul (θ θ' : IdeleClassGroup (𝓞 E) E →ₜ* A) :
    relativeGlobalWeilSubgroupCharacter K L (θ * θ') =
      relativeGlobalWeilSubgroupCharacter K L θ * relativeGlobalWeilSubgroupCharacter K L θ' := by
  refine ContinuousMonoidHom.ext fun x ↦ ?_
  obtain ⟨w, rfl⟩ := (relativeGlobalWeilSubgroupEquiv K L).surjective x
  simp

/-- **Restriction from `W_{L/K}` to `W_{L/E}` is composition with the norm**: the character of
`W_{L/K}` attached to a character `χ` of `C_K` restricts on the image of `W_{L/E}` to the one
attached to `χ ∘ N_{E/K}`. -/
theorem relativeGlobalWeilHomEquiv_comp_subgroupSubtype (χ : IdeleClassGroup (𝓞 K) K →ₜ* A) :
    (relativeGlobalWeilHomEquiv K L A χ).comp
        (ContinuousMonoidHom.subgroupSubtype (relativeGlobalWeilSubgroup K E L)) =
      relativeGlobalWeilSubgroupCharacter K L (χ.comp (ideleClassNormMap K E)) := by
  refine ContinuousMonoidHom.ext fun x ↦ ?_
  obtain ⟨w, rfl⟩ := (relativeGlobalWeilSubgroupEquiv K L).surjective x
  -- The inclusion of `W_{L/E}` in `W_{L/K}` is the norm on idele classes: compare in `C_L`, where
  -- the class of an element is its transfer.
  have h : relativeGlobalWeilToIdeleClass K L (relativeGlobalWeilInclusion K E L w) =
      ideleClassNormMap K E (relativeGlobalWeilToIdeleClass E L w) := by
    refine ideleClassExtension_injective K L ?_
    rw [ideleClassExtension_relativeGlobalWeilToIdeleClass]
    exact transfer_relativeGlobalWeilInclusion w
      (ideleClassExtension_relativeGlobalWeilToIdeleClass w).symm
  simp [h]

end Character

/-! ### The induced representation -/

section Induction

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

/-- The space of the representation of `W_{L/K}` induced from a character `θ` of `C_E`: the
continuous functions `f` on `W_{L/K}` with `f (w * x) = θ(w) f(x)` for `w ∈ W_{L/E}`
(`TauCeti.ClassFieldTheory.mem_relativeGlobalWeilIndV_iff`). -/
abbrev relativeGlobalWeilIndV (θ : IdeleClassGroup (𝓞 E) E →ₜ* Aˣ) :
    Submodule A C(RelativeGlobalWeilGroup K L, A) :=
  ContinuousRep.indV (relativeGlobalWeilSubgroup K E L)
    (ContinuousRep.ofCharacter (relativeGlobalWeilSubgroupCharacter K L θ))

/-- **The representation of `W_{L/K}` induced from a character of `C_E`**, for number fields
`K ⊆ E ⊆ L` with `L/K` Galois. The character `θ : C_E → Aˣ` is a character of `W_{L/E}`, and
`W_{L/K}` acts on the space of functions `TauCeti.ClassFieldTheory.relativeGlobalWeilIndV` by right
translation (`TauCeti.ContinuousRep.ind_apply_apply`). For `A = ℂ` this is the representation
induced from a Hecke character of `E`. -/
abbrev relativeGlobalWeilInd (θ : IdeleClassGroup (𝓞 E) E →ₜ* Aˣ) :
    ContinuousRep (RelativeGlobalWeilGroup K L) A (relativeGlobalWeilIndV K L θ) :=
  ContinuousRep.ind _ _

variable {K L}

/-- A continuous function `f` on `W_{L/K}` belongs to the induced representation exactly when
`f (w * x) = θ(w) f(x)` for all `w` in `W_{L/E}`. -/
theorem mem_relativeGlobalWeilIndV_iff {θ : IdeleClassGroup (𝓞 E) E →ₜ* Aˣ}
    {f : C(RelativeGlobalWeilGroup K L, A)} :
    f ∈ relativeGlobalWeilIndV K L θ ↔ ∀ (w : RelativeGlobalWeilGroup E L) x,
      f (relativeGlobalWeilInclusion K E L w * x) =
        θ (relativeGlobalWeilToIdeleClass E L w) * f x := by
  rw [ContinuousRep.mem_indV, (relativeGlobalWeilSubgroupEquiv K L).surjective.forall]
  simp

instance finite_relativeGlobalWeilIndV (θ : IdeleClassGroup (𝓞 E) E →ₜ* Aˣ) :
    Module.Finite A (relativeGlobalWeilIndV K L θ) :=
  ContinuousRep.moduleFinite_indV _ (isOpen_relativeGlobalWeilSubgroup K E L)

instance free_relativeGlobalWeilIndV (θ : IdeleClassGroup (𝓞 E) E →ₜ* Aˣ) :
    Module.Free A (relativeGlobalWeilIndV K L θ) :=
  ContinuousRep.free_indV _ (isOpen_relativeGlobalWeilSubgroup K E L)

instance isModuleTopology_relativeGlobalWeilIndV (θ : IdeleClassGroup (𝓞 E) E →ₜ* Aˣ) :
    IsModuleTopology A (relativeGlobalWeilIndV K L θ) :=
  ContinuousRep.isModuleTopology_indV_of_finiteIndex _ (isOpen_relativeGlobalWeilSubgroup K E L)

variable (K L) in
/-- **The induced representation has rank `[E : K]`.** -/
theorem finrank_relativeGlobalWeilIndV [Nontrivial A] (θ : IdeleClassGroup (𝓞 E) E →ₜ* Aˣ) :
    finrank A (relativeGlobalWeilIndV K L θ) = finrank K E := by
  rw [ContinuousRep.finrank_indV_of_finiteIndex _ (isOpen_relativeGlobalWeilSubgroup K E L),
    index_range_relativeGlobalWeilInclusion, finrank_self, mul_one]

/-- **Twists of an induced representation**: twisting `Ind(θ)` by the character of `W_{L/K}`
attached to a character `χ` of `C_K` gives `Ind((χ ∘ N_{E/K}) θ)`. A function `f` corresponds to
`x ↦ χ(x) f(x)`. -/
def relativeGlobalWeilIndTwistIso (θ : IdeleClassGroup (𝓞 E) E →ₜ* Aˣ)
    (χ : IdeleClassGroup (𝓞 K) K →ₜ* Aˣ) :
    ContinuousRep.Iso ((relativeGlobalWeilInd K L θ).twist (relativeGlobalWeilHomEquiv K L Aˣ χ))
      (relativeGlobalWeilInd K L (χ.comp (ideleClassNormMap K E) * θ)) :=
  (ContinuousRep.indTwistIso _ _).trans <| .ind <| .ofEquiv <| .mk (.refl A A) fun x ↦ by
    rw [relativeGlobalWeilHomEquiv_comp_subgroupSubtype, relativeGlobalWeilSubgroupCharacter_mul]
    ext
    simp

/-- The isomorphism `TauCeti.ClassFieldTheory.relativeGlobalWeilIndTwistIso` multiplies a function
by `χ`. -/
@[simp]
theorem relativeGlobalWeilIndTwistIso_apply_apply (θ : IdeleClassGroup (𝓞 E) E →ₜ* Aˣ)
    (χ : IdeleClassGroup (𝓞 K) K →ₜ* Aˣ) (f : relativeGlobalWeilIndV K L θ)
    (x : RelativeGlobalWeilGroup K L) :
    (relativeGlobalWeilIndTwistIso θ χ f : C(RelativeGlobalWeilGroup K L, A)) x =
      χ (relativeGlobalWeilToIdeleClass K L x) * (f : C(RelativeGlobalWeilGroup K L, A)) x := by
  simp [relativeGlobalWeilIndTwistIso]

/-- The inverse of `TauCeti.ClassFieldTheory.relativeGlobalWeilIndTwistIso` multiplies a function
by `χ⁻¹`. -/
@[simp]
theorem relativeGlobalWeilIndTwistIso_symm_apply_apply (θ : IdeleClassGroup (𝓞 E) E →ₜ* Aˣ)
    (χ : IdeleClassGroup (𝓞 K) K →ₜ* Aˣ)
    (f : relativeGlobalWeilIndV K L (χ.comp (ideleClassNormMap K E) * θ))
    (x : RelativeGlobalWeilGroup K L) :
    ((relativeGlobalWeilIndTwistIso θ χ).symm f : C(RelativeGlobalWeilGroup K L, A)) x =
      ↑(χ (relativeGlobalWeilToIdeleClass K L x))⁻¹ *
        (f : C(RelativeGlobalWeilGroup K L, A)) x := by
  obtain ⟨f, rfl⟩ := (relativeGlobalWeilIndTwistIso θ χ).surjective f
  simp

/-! ### The determinant -/

/-- **The transfer from `W_{L/K}` to `W_{L/E}` is the inclusion `C_K → C_E`** on idele classes. -/
theorem transfer_relativeGlobalWeilSubgroupEquiv_symm (w : RelativeGlobalWeilGroup K L) :
    MonoidHom.transfer ((relativeGlobalWeilToIdeleClass E L).toMonoidHom.comp
      (relativeGlobalWeilSubgroupEquiv K L).symm.toMulEquiv.toMonoidHom) w =
      ideleClassExtension K E (relativeGlobalWeilToIdeleClass K L w) := by
  refine ideleClassExtension_injective E L ?_
  -- In `C_L`, the class of an element of `W_{L/E}` is its transfer.
  have hcomp : (ideleClassExtension E L).comp
        ((relativeGlobalWeilToIdeleClass E L).toMonoidHom.comp
          (relativeGlobalWeilSubgroupEquiv K L).symm.toMulEquiv.toMonoidHom) =
      ((relativeGlobalWeilExtension E L).transfer (M := IdeleClassGroup (𝓞 L) L)).comp
        (relativeGlobalWeilSubgroupEquiv K L).toMulEquiv.symm.toMonoidHom :=
    MonoidHom.ext fun x ↦ ideleClassExtension_relativeGlobalWeilToIdeleClass _
  have hinl (c : IdeleClassGroup (𝓞 L) L) :
      (relativeGlobalWeilSubgroupEquiv K L ((relativeGlobalWeilExtension E L).inl c) :
        RelativeGlobalWeilGroup K L) = (relativeGlobalWeilExtension K L).inl c :=
    (coe_relativeGlobalWeilSubgroupEquiv K L _).trans (relativeGlobalWeilInclusion_inl K E L c)
  calc ideleClassExtension E L (MonoidHom.transfer _ w)
      = MonoidHom.transfer ((ideleClassExtension E L).comp _) w :=
        (DFunLike.congr_fun (MonoidHom.transfer_comp (A := IdeleClassGroup (𝓞 E) E)
          (B := IdeleClassGroup (𝓞 L) L) _ (ideleClassExtension E L)) w).symm
    _ = MonoidHom.transfer (((relativeGlobalWeilExtension E L).transfer
          (M := IdeleClassGroup (𝓞 L) L)).comp
            (relativeGlobalWeilSubgroupEquiv K L).toMulEquiv.symm.toMonoidHom) w := by rw [hcomp]
    _ = (relativeGlobalWeilExtension K L).transfer (M := IdeleClassGroup (𝓞 L) L) w :=
        DFunLike.congr_fun (GroupExtension.transfer_transfer_comp_symm _ hinl) w
    _ = ideleClassExtension K L (relativeGlobalWeilToIdeleClass K L w) :=
        (ideleClassExtension_relativeGlobalWeilToIdeleClass w).symm
    _ = ideleClassExtension E L
          (ideleClassExtension K E (relativeGlobalWeilToIdeleClass K L w)) :=
        (DFunLike.congr_fun (ideleClassExtension_comp K E L) _).symm

/-- **The determinant of an induced representation.** At `w ∈ W_{L/K}` with idele class `c ∈ C_K`,
the determinant of `Ind(θ)` is the sign of the permutation of `W_{L/K} ⧸ W_{L/E}` given by `w`,
times the value of `θ` at the image of `c` in `C_E`. -/
theorem det_relativeGlobalWeilInd_apply (θ : IdeleClassGroup (𝓞 E) E →ₜ* Aˣ)
    (w : RelativeGlobalWeilGroup K L) :
    (relativeGlobalWeilInd K L θ).det w =
      Units.map (Int.castRingHom A).toMonoidHom
          ((relativeGlobalWeilSubgroup K E L).quotientSign w) *
        θ (ideleClassExtension K E (relativeGlobalWeilToIdeleClass K L w)) := by
  nontriviality A
  have h : MonoidHom.transfer
        (relativeGlobalWeilSubgroupCharacter K L θ : relativeGlobalWeilSubgroup K E L →* Aˣ) w =
      θ (ideleClassExtension K E (relativeGlobalWeilToIdeleClass K L w)) :=
    calc _ = MonoidHom.transfer (θ.toMonoidHom.comp
            ((relativeGlobalWeilToIdeleClass E L).toMonoidHom.comp
              (relativeGlobalWeilSubgroupEquiv K L).symm.toMulEquiv.toMonoidHom)) w :=
          congrArg (MonoidHom.transfer · w) <|
            MonoidHom.ext fun x ↦ relativeGlobalWeilHomEquiv_apply θ _
      _ = θ (MonoidHom.transfer _ w) :=
          DFunLike.congr_fun
            (MonoidHom.transfer_comp (A := IdeleClassGroup (𝓞 E) E) _ θ.toMonoidHom) w
      _ = _ := congrArg θ (transfer_relativeGlobalWeilSubgroupEquiv_symm w)
  rw [relativeGlobalWeilInd, ContinuousRep.det_ind _ (isOpen_relativeGlobalWeilSubgroup K E L),
    finrank_self, ContinuousRep.det_ofCharacter, mul_apply, h, pow_apply, pow_one,
    MonoidHom.comp_apply]

end Induction

/-! ### Irreducibility -/

section Irreducible

variable {K L} {k : Type*} [Field k] [TopologicalSpace k] [IsTopologicalRing k]

/-- **Irreducibility in degrees two and three.** Let `E/K` be an extension of degree `2` or `3`, not
necessarily Galois. The representation of `W_{L/K}` induced from a character `θ` of `C_E` is
irreducible exactly when `θ` is not the composite of a character of `C_K` with the norm. -/
theorem isIrreducible_relativeGlobalWeilInd_iff (h : finrank K E = 2 ∨ finrank K E = 3)
    {θ : IdeleClassGroup (𝓞 E) E →ₜ* kˣ} :
    (relativeGlobalWeilInd K L θ).toRepresentation.IsIrreducible ↔
      ∀ χ : IdeleClassGroup (𝓞 K) K →ₜ* kˣ, χ.comp (ideleClassNormMap K E) ≠ θ := by
  rw [← index_range_relativeGlobalWeilInclusion K E L] at h
  refine (ContinuousRep.isIrreducible_ind_ofCharacter_iff
    (isOpen_relativeGlobalWeilSubgroup K E L) h _).trans ?_
  rw [(relativeGlobalWeilHomEquiv K L kˣ).surjective.forall]
  refine forall_congr' fun χ ↦ ?_
  rw [relativeGlobalWeilHomEquiv_comp_subgroupSubtype,
    (relativeGlobalWeilSubgroupCharacter_injective K L).ne_iff]

/-- **Irreducibility for a cyclic extension of degree two or three.** If `E/K` has degree `2` or `3`
and `σ` is a nontrivial automorphism, so that `E/K` is Galois, the representation induced from a
Hecke character `θ` of `E` is irreducible exactly when `θ` is not `σ`-invariant. -/
theorem isIrreducible_relativeGlobalWeilInd_iff_exists_apply_smul_ne
    (h : finrank K E = 2 ∨ finrank K E = 3) {σ : Gal(E/K)} (hσ : σ ≠ 1) {θ : HeckeCharacter E} :
    Representation.IsIrreducible (k := ℂ) (V := relativeGlobalWeilIndV K L θ)
        (relativeGlobalWeilInd K L θ).toRepresentation ↔
      ∃ c, θ (σ • c) ≠ θ c := by
  have hp : (finrank K E).Prime := by
    obtain h | h := h <;> rw [h]
    exacts [Nat.prime_two, Nat.prime_three]
  have := isGalois_of_prime_finrank_of_exists_aut_ne_one K E hp ⟨σ, hσ⟩
  have : Fact (Nat.card Gal(E/K)).Prime := ⟨IsGalois.card_aut_eq_finrank K E ▸ hp⟩
  have hgen (τ : Gal(E/K)) : τ ∈ Subgroup.zpowers σ := mem_zpowers_of_prime_card rfl hσ
  rw [isIrreducible_relativeGlobalWeilInd_iff h, ← not_forall,
    ← HeckeCharacter.mem_range_baseChange_iff_forall_apply_smul_eq hgen, MonoidHom.mem_range,
    not_exists]
  exact forall_congr' fun χ ↦ not_congr <| Eq.congr_left <|
    ContinuousMonoidHom.ext fun c ↦ (HeckeCharacter.baseChange_apply χ c).symm

end Irreducible

end TauCeti.ClassFieldTheory
