/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Cohomology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Etale
import TauCeti.RepresentationTheory.Homological.ContCohomology.DeltaNaturality

/-!
# The Kummer sequence of an isogeny of abelian varieties

Let `φ : A ⟶ B` be a surjective étale homomorphism of abelian varieties over a field `K`, for
example an isogeny whose degree is invertible in `K`
(`AbelianVariety.etale_of_natCast_deg_ne_zero`); over a field of characteristic zero this is every
isogeny (`AbelianVariety.IsIsogeny.etale_of_charZero`). For every extension `L` of `K`, `φ` is
surjective on points over `Lˢ`, so there is a short exact sequence of discrete `G_L`-modules

```text
0 → A(Lˢ)[φ] → A(Lˢ) → B(Lˢ) → 0.
```

Its connecting map is the **Kummer map** `B(L) → H¹(G_L, A(Lˢ)[φ])`: the class of `P` is
represented by `σ ↦ σ Q - Q` for any `Q ∈ A(Lˢ)` with `φ(Q) = P`. Its kernel is `φ(A(L))` and its
image is the kernel of `H¹(G_L, A(Lˢ)[φ]) → H¹(G_L, A(Lˢ))`, so there is an exact sequence

```text
0 → B(L) / φ(A(L)) → H¹(G_L, A(Lˢ)[φ]) → H¹(G_L, A(Lˢ)).
```

The Kummer map commutes with restriction to a larger field and with commutative squares of
homomorphisms. The second statement contains the compatibility with a composite `φ ≫ ψ`: the map
`A[φ] → A[φ ≫ ψ]` corresponds to `ψ : B(L) → C(L)`, and `φ : A[φ ≫ ψ] → B[ψ]` to the identity of
`C(L)`.

## Main definitions

* `AbelianVariety.kummerShortExact`: the Kummer sequence of `φ`.
* `AbelianVariety.kummerMap`: the Kummer map `B(L) → H¹(G_L, A(Lˢ)[φ])`.
* `AbelianVariety.kummerClassMap`: the induced map on `B(L) / φ(A(L))`.
* `AbelianVariety.localKummerCondition`: the kernel of `H¹(G_L, A(Lˢ)[φ]) → H¹(G_L, A(Lˢ))`.

## Main results

* `AbelianVariety.kummerMap_eq_H1pi`: the cocycle of a Kummer class.
* `AbelianVariety.ker_kummerMap` and `AbelianVariety.range_kummerMap`: the kernel and the image of
  the Kummer map.
* `AbelianVariety.kummerClassMap_injective`: `B(L) / φ(A(L))` injects into `H¹(G_L, A(Lˢ)[φ])`.
* `AbelianVariety.explicitCoeff1_pointCoeffMap_eq_zero_iff`: exactness at `H¹(G_L, A(Lˢ))`.
* `AbelianVariety.kerRes_kummerMap`: the Kummer map is natural in the field.
* `AbelianVariety.explicitCoeff1_kerCoeffMap_kummerMap`,
  `AbelianVariety.explicitCoeff1_kummerMap_comp_left` and
  `AbelianVariety.explicitCoeff1_kummerMap_comp_right`: the Kummer map is natural in commutative
  squares and in compositions of isogenies.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, I, §3 and §6.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open TauCeti.ContCohomology
open scoped Hom

universe u

variable {K : Type u} [Field K] {A B C A' B' : AbelianVariety K}

variable (L : Type u) [Field L] [Algebra K L]

/-! ### The local Kummer condition -/

/-- **The local Kummer condition** of a homomorphism `φ : A ⟶ B` over an extension `L` of `K`: the
kernel of `H¹(G_L, A(Lˢ)[φ]) → H¹(G_L, A(Lˢ))`. For `φ` surjective and étale it is the image of the
Kummer map `B(L) → H¹(G_L, A(Lˢ)[φ])` (`AbelianVariety.range_kummerMap`). -/
def localKummerCondition (φ : A ⟶ B) : AddSubgroup (H1 (AbsoluteGaloisGroup L) (KerCoeff L φ)) :=
  (explicitCoeff1 _ _ (pointCoeffMap L φ).kerSubtype continuous_of_discreteTopology).ker

/-- The local Kummer condition is the kernel of the map induced by the inclusion of the kernel of
`φ`. -/
theorem localKummerCondition_def (φ : A ⟶ B) :
    localKummerCondition L φ =
      (explicitCoeff1 _ _ (pointCoeffMap L φ).kerSubtype continuous_of_discreteTopology).ker :=
  (rfl)

variable {L} in
/-- A class satisfies the local Kummer condition exactly when its image in `H¹(G_L, A(Lˢ))`
vanishes. -/
@[simp]
theorem mem_localKummerCondition_iff {φ : A ⟶ B}
    {x : H1 (AbsoluteGaloisGroup L) (KerCoeff L φ)} :
    x ∈ localKummerCondition L φ ↔ explicitCoeff1 _ _ (pointCoeffMap L φ).kerSubtype
      continuous_of_discreteTopology x = 0 :=
  Iff.rfl

variable (φ : A ⟶ B) [Surjective (Hom.toSchemeHom φ)] [Etale (Hom.toSchemeHom φ)]

/-! ### The Kummer sequence -/

/-- **A surjective étale homomorphism is surjective on points over `Lˢ`.** -/
theorem pointCoeffMap_surjective : Function.Surjective (pointCoeffMap L φ) := fun P ↦ by
  obtain ⟨Q, hQ⟩ := exists_comp_eq_of_isSepClosed (f := φ) ((B.pointCoeffEquiv L).symm P).toMul
  refine ⟨A.pointCoeffEquiv L (.ofMul Q), (B.pointCoeffEquiv L).symm.injective ?_⟩
  rw [pointCoeffEquiv_symm_pointCoeffMap, AddEquiv.symm_apply_apply]
  exact Additive.toMul.injective ((Points.toMul_mapHom φ _).trans hQ)

/-- **The Kummer sequence** `0 → A(Lˢ)[φ] → A(Lˢ) → B(Lˢ) → 0` of a surjective étale homomorphism
`φ : A ⟶ B`, as a short exact sequence of discrete `G_L`-modules. -/
def kummerShortExact :
    DiscreteShortExact (AbsoluteGaloisGroup L) (KerCoeff L φ) (A.PointCoeff L)
      (B.PointCoeff L) where
  incl := (pointCoeffMap L φ : A.PointCoeff L →+ B.PointCoeff L).ker.subtype
  proj := pointCoeffMap L φ
  incl_equivariant _ _ := rfl
  proj_equivariant σ P := map_smul (pointCoeffMap L φ) σ P
  incl_injective := Subtype.val_injective
  proj_surjective := pointCoeffMap_surjective L φ
  exact := by rw [AddMonoidHom.exact_iff, AddSubgroup.range_subtype]

/-- The inclusion of the Kummer sequence is the inclusion of the kernel of `φ`. -/
@[simp]
theorem kummerShortExact_incl :
    (kummerShortExact L φ).incl =
      (pointCoeffMap L φ : A.PointCoeff L →+ B.PointCoeff L).ker.subtype :=
  (rfl)

/-- The projection of the Kummer sequence is the action of `φ` on `A(Lˢ)`. -/
@[simp]
theorem kummerShortExact_proj :
    (kummerShortExact L φ).proj = (pointCoeffMap L φ : A.PointCoeff L →+ B.PointCoeff L) :=
  (rfl)

/-- The equivariant inclusion of the Kummer sequence is the inclusion of the kernel of `φ`. -/
@[simp]
theorem kummerShortExact_inclDistribMulActionHom :
    (kummerShortExact L φ).inclDistribMulActionHom = (pointCoeffMap L φ).kerSubtype :=
  DistribMulActionHom.ext fun P ↦ by
    rw [DiscreteShortExact.inclDistribMulActionHom_apply, kummerShortExact_incl,
      DistribMulActionHom.kerSubtype_apply, AddSubgroup.coe_subtype]

/-- The equivariant projection of the Kummer sequence is the action of `φ` on `A(Lˢ)`. -/
@[simp]
theorem kummerShortExact_projDistribMulActionHom :
    (kummerShortExact L φ).projDistribMulActionHom = pointCoeffMap L φ :=
  DistribMulActionHom.ext fun P ↦ by
    rw [DiscreteShortExact.projDistribMulActionHom_apply, kummerShortExact_proj,
      AddMonoidHom.coe_ofClass]

/-! ### The Kummer map -/

/-- **The Kummer map** `B(L) → H¹(G_L, A(Lˢ)[φ])` of a surjective étale homomorphism `φ : A ⟶ B`:
the connecting homomorphism of its Kummer sequence, read on `B(L)` as the group of invariants of
`B(Lˢ)`. -/
def kummerMap : B.Points L →+ H1 (AbsoluteGaloisGroup L) (KerCoeff L φ) :=
  (kummerShortExact L φ).explicitDelta0.comp (B.basePointEquivInvariants L).toAddMonoidHom

/-- The Kummer map is the connecting homomorphism of the Kummer sequence. -/
theorem kummerMap_apply (P : B.Points L) :
    kummerMap L φ P = (kummerShortExact L φ).explicitDelta0 (B.basePointEquivInvariants L P) :=
  (rfl)

/-- The Kummer map as a composite of homomorphisms. -/
theorem kummerMap_eq_comp :
    kummerMap L φ = (kummerShortExact L φ).explicitDelta0.comp
      (B.basePointEquivInvariants L).toAddMonoidHom :=
  (rfl)

omit [Surjective (Hom.toSchemeHom φ)] [Etale (Hom.toSchemeHom φ)] in
variable {L φ} in
/-- A function `z` whose values in `A(Lˢ)` are `σ Q - Q` is a continuous cocycle. -/
theorem mem_Z1_of_coe_eq_smul_sub {Q : A.PointCoeff L} {z : AbsoluteGaloisGroup L → KerCoeff L φ}
    (hz : ∀ σ, (z σ : A.PointCoeff L) = σ • Q - Q) :
    z ∈ Z1 (AbsoluteGaloisGroup L) (KerCoeff L φ) :=
  mem_Z1_of_injective_comp_eq_d0 (φ := AddSubgroup.subtype _) Subtype.val_injective
    (fun _ _ ↦ rfl) hz

variable {L φ} in
/-- **The Kummer class of `P` is represented by the cocycle `σ ↦ σ Q - Q`**, for any `Q ∈ A(Lˢ)`
with `φ(Q) = P`. -/
theorem kummerMap_eq_H1pi {P : B.Points L} {Q : A.PointCoeff L}
    (hQ : pointCoeffMap L φ Q = B.basePointCoeff L P)
    {z : AbsoluteGaloisGroup L → KerCoeff L φ} (hz : ∀ σ, (z σ : A.PointCoeff L) = σ • Q - Q) :
    kummerMap L φ P = H1pi _ _ ⟨z, mem_Z1_of_coe_eq_smul_sub hz⟩ :=
  (kummerShortExact L φ).explicitDelta0_apply _
    (hQ.trans (coe_basePointEquivInvariants P).symm) hz

/-- **The kernel of the Kummer map is `φ(A(L))`.** -/
theorem ker_kummerMap : (kummerMap L φ).ker = (Points.mapHom L φ).range :=
  (kummerShortExact L φ).ker_explicitDelta0_comp
    (e := (B.basePointEquivInvariants L).toAddMonoidHom)
    (eY := (A.basePointEquivInvariants L).toAddMonoidHom)
    (B.basePointEquivInvariants L).injective (A.basePointEquivInvariants L).surjective
    fun P ↦ Subtype.ext <| by
      rw [coe_explicitCoeff0, kummerShortExact_projDistribMulActionHom]
      exact (congrArg _ (coe_basePointEquivInvariants P)).trans
        ((pointCoeffMap_basePointCoeff φ P).trans (coe_basePointEquivInvariants _).symm)

variable {L φ} in
/-- A point has trivial Kummer class exactly when it is the image of a point of `A(L)`. -/
theorem kummerMap_eq_zero_iff {P : B.Points L} :
    kummerMap L φ P = 0 ↔ ∃ Q : A.Points L, Points.mapHom L φ Q = P := by
  rw [← AddMonoidHom.mem_ker, ker_kummerMap, AddMonoidHom.mem_range]

/-- **The image of the Kummer map is the kernel of `H¹(G_L, A(Lˢ)[φ]) → H¹(G_L, A(Lˢ))`.** -/
theorem range_kummerMap : (kummerMap L φ).range = localKummerCondition L φ := by
  rw [kummerMap_eq_comp, (kummerShortExact L φ).range_explicitDelta0_comp
    (B.basePointEquivInvariants L).surjective, localKummerCondition_def]
  simp only [kummerShortExact_inclDistribMulActionHom]

/-- The image of the Kummer map in `H¹(G_L, A(Lˢ))` is zero. -/
@[simp]
theorem explicitCoeff1_kerSubtype_kummerMap (P : B.Points L) :
    explicitCoeff1 _ _ (pointCoeffMap L φ).kerSubtype continuous_of_discreteTopology
      (kummerMap L φ P) = 0 :=
  mem_localKummerCondition_iff.1 (range_kummerMap L φ ▸ ⟨P, rfl⟩)

/-- **The Kummer map on `B(L) / φ(A(L))`.** It is injective
(`AbelianVariety.kummerClassMap_injective`). -/
def kummerClassMap :
    B.Points L ⧸ (Points.mapHom L φ).range →+ H1 (AbsoluteGaloisGroup L) (KerCoeff L φ) :=
  QuotientAddGroup.lift _ (kummerMap L φ) (ker_kummerMap L φ).ge

@[simp]
theorem kummerClassMap_mk (P : B.Points L) :
    kummerClassMap L φ (QuotientAddGroup.mk P) = kummerMap L φ P :=
  (rfl)

/-- **`B(L) / φ(A(L))` injects into `H¹(G_L, A(Lˢ)[φ])`.** -/
theorem kummerClassMap_injective : Function.Injective (kummerClassMap L φ) :=
  (QuotientAddGroup.injective_lift_iff _ _ _).2 (ker_kummerMap L φ).symm

/-- **The sequence `B(L) / φ(A(L)) → H¹(G_L, A(Lˢ)[φ]) → H¹(G_L, A(Lˢ))` is exact.** -/
theorem exact_kummerClassMap :
    Function.Exact (kummerClassMap L φ)
      (explicitCoeff1 _ _ (pointCoeffMap L φ).kerSubtype continuous_of_discreteTopology) := by
  rw [AddMonoidHom.exact_iff, ← localKummerCondition_def, ← range_kummerMap]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨P, rfl⟩
    exact ⟨QuotientAddGroup.mk P, kummerClassMap_mk L φ P⟩
  · rintro _ ⟨P, rfl⟩
    obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective P
    exact ⟨P, (kummerClassMap_mk L φ P).symm⟩

variable {L} in
/-- **The sequence `H¹(G_L, A(Lˢ)[φ]) → H¹(G_L, A(Lˢ)) → H¹(G_L, B(Lˢ))` is exact.** -/
theorem explicitCoeff1_pointCoeffMap_eq_zero_iff
    {x : H1 (AbsoluteGaloisGroup L) (A.PointCoeff L)} :
    explicitCoeff1 _ _ (pointCoeffMap L φ) continuous_of_discreteTopology x = 0 ↔
      ∃ y, explicitCoeff1 _ _ (pointCoeffMap L φ).kerSubtype continuous_of_discreteTopology y =
        x := by
  have h := (kummerShortExact L φ).explicitLongExact_H1B
  simp only [kummerShortExact_inclDistribMulActionHom,
    kummerShortExact_projDistribMulActionHom] at h
  exact (SetLike.ext_iff.1 h x).symm

/-! ### Naturality -/

variable {L}

/-- **The Kummer map is natural in the field**: for a tower `K → L → M`, the restriction to `M` of
the Kummer class of `P ∈ B(L)` is the Kummer class of the image of `P` in `B(M)`. -/
@[simp]
theorem kerRes_kummerMap {M : Type u} [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    (τ : SeparableClosure L →ₐ[L] SeparableClosure M) (P : B.Points L) :
    kerRes τ φ (kummerMap L φ P) =
      kummerMap M φ (Points.map (IsScalarTower.toAlgHom K L M) P) := by
  rw [kummerMap_apply, kummerMap_apply, kerRes_eq_explicitMap1]
  exact (kummerShortExact L φ).explicitDelta0_naturality (kummerShortExact M φ)
    (absoluteGaloisGroupMap τ) (kerCoeffBaseChange φ τ) (A.pointCoeffBaseChange τ)
    (B.pointCoeffBaseChange τ) (kerCoeffBaseChange_smul τ) (pointCoeffBaseChange_smul τ)
    (fun P ↦ (coe_kerCoeffBaseChange τ P).symm) (pointCoeffBaseChange_pointCoeffMap τ φ)
    _ _ ((coe_basePointEquivInvariants _).trans
      ((pointCoeffBaseChange_basePointCoeff τ P).symm.trans
        (congrArg _ (coe_basePointEquivInvariants P).symm)))

/-- **The Kummer map is natural in commutative squares**: for `φ ≫ β = α ≫ φ'`, the map
`H¹(G_L, A(Lˢ)[φ]) → H¹(G_L, A'(Lˢ)[φ'])` induced by `α` sends the Kummer class of `P` to that of
`β(P)`. -/
theorem explicitCoeff1_kerCoeffMap_kummerMap (φ' : A' ⟶ B') [Surjective (Hom.toSchemeHom φ')]
    [Etale (Hom.toSchemeHom φ')] (α : A ⟶ A') (β : B ⟶ B') (h : φ ≫ β = α ≫ φ')
    (P : B.Points L) :
    explicitCoeff1 _ _ (kerCoeffMap L α β h) continuous_of_discreteTopology (kummerMap L φ P) =
      kummerMap L φ' (Points.mapHom L β P) := by
  rw [kummerMap_apply, kummerMap_apply, explicitCoeff1_eq_explicitMap1]
  refine (kummerShortExact L φ).explicitDelta0_naturality (kummerShortExact L φ')
    (.id _) (kerCoeffMap L α β h) (pointCoeffMap L α : A.PointCoeff L →+ A'.PointCoeff L)
    (pointCoeffMap L β : B.PointCoeff L →+ B'.PointCoeff L) _
    (fun σ Q ↦ map_smul (pointCoeffMap L α) σ Q) (fun P ↦ (coe_kerCoeffMap α β h P).symm)
    (fun Q ↦ ?_) _ _ ((coe_basePointEquivInvariants _).trans
      ((pointCoeffMap_basePointCoeff β P).symm.trans
        (congrArg _ (coe_basePointEquivInvariants P).symm)))
  exact DFunLike.congr_fun ((pointCoeffMap_comp (L := L) φ β).symm.trans
    ((congrArg (pointCoeffMap L) h).trans (pointCoeffMap_comp α φ'))) Q

/-- **The Kummer map of a composite, on the left**: the map induced by `A[φ] → A[φ ≫ ψ]` sends the
Kummer class of `P ∈ B(L)` for `φ` to the Kummer class of `ψ(P)` for `φ ≫ ψ`. -/
theorem explicitCoeff1_kummerMap_comp_left (ψ : B ⟶ C) [Surjective (Hom.toSchemeHom (φ ≫ ψ))]
    [Etale (Hom.toSchemeHom (φ ≫ ψ))] (P : B.Points L) :
    explicitCoeff1 _ _ (kerCoeffMap L (𝟙 A) ψ (Category.id_comp (φ ≫ ψ)).symm)
      continuous_of_discreteTopology (kummerMap L φ P) =
        kummerMap L (φ ≫ ψ) (Points.mapHom L ψ P) :=
  explicitCoeff1_kerCoeffMap_kummerMap φ (φ ≫ ψ) _ _ _ P

omit [Surjective (Hom.toSchemeHom φ)] [Etale (Hom.toSchemeHom φ)] in
/-- **The Kummer map of a composite, on the right**: the map induced by `φ : A[φ ≫ ψ] → B[ψ]` sends
the Kummer class of `P ∈ C(L)` for `φ ≫ ψ` to its Kummer class for `ψ`. -/
theorem explicitCoeff1_kummerMap_comp_right (ψ : B ⟶ C) [Surjective (Hom.toSchemeHom ψ)]
    [Etale (Hom.toSchemeHom ψ)] [Surjective (Hom.toSchemeHom (φ ≫ ψ))]
    [Etale (Hom.toSchemeHom (φ ≫ ψ))] (P : C.Points L) :
    explicitCoeff1 _ _ (kerCoeffMap L φ (𝟙 C) (Category.comp_id (φ ≫ ψ)))
      continuous_of_discreteTopology (kummerMap L (φ ≫ ψ) P) = kummerMap L ψ P := by
  rw [explicitCoeff1_kerCoeffMap_kummerMap, Points.mapHom_id, AddMonoidHom.id_apply]

end TauCeti.AlgebraicGeometry.AbelianVariety
