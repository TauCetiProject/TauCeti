/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PuncturedSpectrum
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Support
import TauCeti.AlgebraicGeometry.Sites.Fppf.Support.Integral

/-!
# Local fppf cohomology

Let `R` be a local ring with maximal ideal `𝔪` and punctured spectrum `U_R = Spec R ∖ {𝔪}`. For an
abelian sheaf `F` on the big fppf site of `Spec R`, the local fppf cohomology `Hⁿ_𝔪(R, F)` is the
fppf cohomology of `Spec R` with supports in the closed point. It measures the difference between
the cohomology of `Spec R` and that of `U_R`, through the long exact sequence

`⋯ ⟶ Hⁿ_𝔪(R, F) ⟶ Hⁿ(Spec R, F) ⟶ Hⁿ(U_R, F) ⟶ Hⁿ⁺¹_𝔪(R, F) ⟶ ⋯`,

and `H⁰_𝔪(R, F)` is the group of sections over `Spec R` that vanish on `U_R`.

The groups are those of `AlgebraicGeometry.Scheme.fppfCohomologyWithSupport`, whose maps
`fppfCohomologyWithSupport.toFppfCohomology` and `fppfCohomologyWithSupport.map` apply to them
directly. The open complement of the closed point is only propositionally equal to
`TauCeti.IsLocalRing.puncturedSpectrum R`, so this file restates degree zero and the connecting maps
in terms of the punctured spectrum.

## Main declarations

* `TauCeti.localFppfCohomology R F n`: the group `Hⁿ_𝔪(R, F)`;
* `TauCeti.localFppfCohomology.zeroEquiv`: `H⁰_𝔪(R, F)` is the kernel of `F(Spec R) ⟶ F(U_R)`;
* `TauCeti.localFppfCohomology.δ`: the connecting map `Hⁿ(U_R, F) ⟶ Hⁿ⁺¹_𝔪(R, F)`, natural in `F` by
  `TauCeti.localFppfCohomology.map_δ`;
* `TauCeti.localFppfCohomology.exact_toFppfCohomology_restrict`,
  `TauCeti.localFppfCohomology.exact_restrict_δ` and
  `TauCeti.localFppfCohomology.exact_δ_toFppfCohomology`: the long exact sequence;
* `TauCeti.localFppfCohomology.toFppfCohomology_bijective_of_ringKrullDim_eq_zero`: in dimension
  zero the local groups are the absolute ones;
* `TauCeti.localFppfCohomology.subsingleton_zero_Ga_of_ringKrullDim_ne_zero` and
  `TauCeti.localFppfCohomology.subsingleton_zero_Gm_of_ringKrullDim_ne_zero`: over a reduced local
  ring of positive dimension, `𝔾_a` and `𝔾_m` have no local cohomology in degree zero.

## References

* K. Česnavičius and P. Scholze, *Purity for flat cohomology*, Ann. of Math. 199 (2024).
-/

public section

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory Opposite

namespace TauCeti

variable (R : Type u) [CommRing R] [IsLocalRing R]

/-- **Local fppf cohomology** `Hⁿ_𝔪(R, F)` of a local ring `R`, with coefficients in an abelian
sheaf `F` on the big fppf site of `Spec R`: the fppf cohomology of `Spec R` with supports in the
closed point. -/
abbrev localFppfCohomology (F : Sheaf (fppfTopology.over (Spec (.of R))) AddCommGrpCat.{u + 1})
    (n : ℕ) : Type (u + 1) :=
  fppfCohomologyWithSupport F (Over.mk (𝟙 (Spec (.of R)))) (IsLocalRing.closedPointCloseds R) n

namespace localFppfCohomology

noncomputable section

/-- The complement of the closed point is the punctured spectrum, as an isomorphism of schemes over
`Spec R`. -/
def complIso :
    overOpens (Over.mk (𝟙 (Spec (.of R)))) (IsLocalRing.closedPointCloseds R).compl ≅
      overOpens (Over.mk (𝟙 (Spec (.of R)))) (IsLocalRing.puncturedSpectrum R) :=
  Over.isoMk (Scheme.isoOfEq _ (IsLocalRing.compl_closedPointCloseds R)) (by simp)

@[reassoc (attr := simp)]
lemma complIso_hom_comp_overOpensι :
    (complIso R).hom ≫ overOpensι (Over.mk (𝟙 (Spec (.of R)))) (IsLocalRing.puncturedSpectrum R) =
      overOpensι _ _ := by
  ext1
  simp [complIso]

@[reassoc (attr := simp)]
lemma complIso_inv_comp_overOpensι :
    (complIso R).inv ≫ overOpensι _ _ =
      overOpensι (Over.mk (𝟙 (Spec (.of R)))) (IsLocalRing.puncturedSpectrum R) := by
  rw [Iso.inv_comp_eq, complIso_hom_comp_overOpensι]

variable {R} (F : Sheaf (fppfTopology.over (Spec (.of R))) AddCommGrpCat.{u + 1})

/-! ### Degree zero -/

/-- **Degree-zero local cohomology** is the group of sections over `Spec R` that vanish on the
punctured spectrum: `H⁰_𝔪(R, F) = ker(F(Spec R) ⟶ F(U_R))`. -/
def zeroEquiv :
    localFppfCohomology R F 0 ≃+
      (F.obj.map (overOpensι (Over.mk (𝟙 (Spec (.of R))))
        (IsLocalRing.puncturedSpectrum R)).op).hom.ker :=
  (fppfCohomologyWithSupport.zeroEquiv F _ _).trans <| AddEquiv.addSubgroupCongr <| by
    ext x
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, ← complIso_hom_comp_overOpensι, op_comp,
      Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
    exact map_eq_zero_iff _ (ConcreteCategory.injective_of_mono_of_preservesPullback
      (F.obj.map (complIso R).hom.op))

/-- `zeroEquiv` has the same underlying section as `fppfCohomologyWithSupport.zeroEquiv`. -/
@[simp]
lemma coe_zeroEquiv (x : localFppfCohomology R F 0) :
    (zeroEquiv F x : F.obj.obj (op (Over.mk (𝟙 (Spec (.of R)))))) =
      fppfCohomologyWithSupport.zeroEquiv F _ _ x :=
  (rfl)

/-! ### The long exact sequence -/

/-- The connecting map `Hⁿ(U_R, F) ⟶ Hⁿ⁺¹_𝔪(R, F)` of the long exact sequence of local
cohomology. -/
def δ {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    fppfCohomology F (overOpens (Over.mk (𝟙 (Spec (.of R)))) (IsLocalRing.puncturedSpectrum R))
        n₀ →+ localFppfCohomology R F n₁ :=
  (fppfCohomologyWithSupport.δ F _ _ h).comp (fppfCohomology.restrict F (complIso R).hom n₀)

/-- The connecting map of local cohomology is the one of cohomology with supports, after restriction
along `complIso`. -/
lemma δ_apply {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁)
    (x : fppfCohomology F
      (overOpens (Over.mk (𝟙 (Spec (.of R)))) (IsLocalRing.puncturedSpectrum R)) n₀) :
    δ F h x =
      fppfCohomologyWithSupport.δ F _ _ h (fppfCohomology.restrict F (complIso R).hom n₀ x) :=
  (rfl)

/-- The long exact sequence of local cohomology is exact at `Hⁿ(Spec R, F)`. -/
theorem exact_toFppfCohomology_restrict (n : ℕ) :
    Function.Exact
      (fppfCohomologyWithSupport.toFppfCohomology F (Over.mk (𝟙 (Spec (.of R))))
        (IsLocalRing.closedPointCloseds R) n)
      (fppfCohomology.restrict F
        (overOpensι (Over.mk (𝟙 (Spec (.of R)))) (IsLocalRing.puncturedSpectrum R)) n) := fun x ↦ by
  rw [← fppfCohomologyWithSupport.exact_toFppfCohomology_restrict F _ _ n x,
    ← complIso_hom_comp_overOpensι, fppfCohomology.restrict_comp,
    ← fppfCohomology.restrictAddEquiv_apply, map_eq_zero_iff _ (AddEquiv.injective _)]

/-- The long exact sequence of local cohomology is exact at `Hⁿ(U_R, F)`. -/
theorem exact_restrict_δ {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    Function.Exact
      (fppfCohomology.restrict F
        (overOpensι (Over.mk (𝟙 (Spec (.of R)))) (IsLocalRing.puncturedSpectrum R)) n₀)
      (δ F h) := fun x ↦ by
  rw [δ_apply, fppfCohomologyWithSupport.exact_restrict_δ F _ _ h]
  refine exists_congr fun y ↦ ?_
  rw [← complIso_hom_comp_overOpensι, fppfCohomology.restrict_comp,
    ← fppfCohomology.restrictAddEquiv_apply, ← fppfCohomology.restrictAddEquiv_apply,
    EmbeddingLike.apply_eq_iff_eq]

/-- The long exact sequence of local cohomology is exact at `Hⁿ⁺¹_𝔪(R, F)`. -/
theorem exact_δ_toFppfCohomology {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁) :
    Function.Exact (δ F h)
      (fppfCohomologyWithSupport.toFppfCohomology F (Over.mk (𝟙 (Spec (.of R))))
        (IsLocalRing.closedPointCloseds R) n₁) :=
  fun x ↦ (fppfCohomologyWithSupport.exact_δ_toFppfCohomology F _ _ h x).trans
    ⟨fun ⟨y, hy⟩ ↦ ⟨(fppfCohomology.restrictAddEquiv F (complIso R) n₀).symm y, by
      rw [δ_apply, ← fppfCohomology.restrictAddEquiv_apply, AddEquiv.apply_symm_apply, hy]⟩,
      fun ⟨y, hy⟩ ↦ ⟨fppfCohomology.restrict F (complIso R).hom n₀ y,
        (δ_apply F h y).symm.trans hy⟩⟩

variable {F} in
/-- The connecting maps of local cohomology commute with change of coefficients. -/
lemma map_δ {G : Sheaf (fppfTopology.over (Spec (.of R))) AddCommGrpCat.{u + 1}} (φ : F ⟶ G)
    {n₀ n₁ : ℕ} (h : 1 + n₀ = n₁)
    (x : fppfCohomology F
      (overOpens (Over.mk (𝟙 (Spec (.of R)))) (IsLocalRing.puncturedSpectrum R)) n₀) :
    fppfCohomologyWithSupport.map φ _ _ n₁ (δ F h x) = δ G h (fppfCohomology.map φ _ n₀ x) := by
  rw [δ_apply, δ_apply, fppfCohomologyWithSupport.map_δ, fppfCohomology.restrict_map]

/-! ### Dimension zero and degree zero -/

/-- For a local ring of dimension zero the punctured spectrum is empty, and local cohomology is the
cohomology of `Spec R`. -/
theorem toFppfCohomology_bijective_of_ringKrullDim_eq_zero (hR : ringKrullDim R = 0) (n : ℕ) :
    Function.Bijective
      (fppfCohomologyWithSupport.toFppfCohomology F (Over.mk (𝟙 (Spec (.of R))))
        (IsLocalRing.closedPointCloseds R) n) :=
  fppfCohomologyWithSupport.toFppfCohomology_bijective_of_eq_top
    ((IsLocalRing.closedPointCloseds_eq_top_iff R).2 hR) n

variable (R)

/-- In positive dimension the complement of the closed point is dense. -/
private lemma dense_compl_closedPointCloseds (hR : ringKrullDim R ≠ 0) :
    Dense ((IsLocalRing.closedPointCloseds R).compl : Set (Spec (.of R))) := by
  have h := IsLocalRing.dense_compl_singleton_closedPoint_iff.2
    (ringKrullDim_nonneg_of_nontrivial.lt_of_ne' hR)
  rwa [← IsLocalRing.coe_puncturedSpectrum, ← IsLocalRing.compl_closedPointCloseds] at h

variable [_root_.IsReduced R]

/-- Over a reduced local ring of positive dimension, `H⁰_𝔪(R, 𝔾_a) = 0`. -/
theorem subsingleton_zero_Ga_of_ringKrullDim_ne_zero (hR : ringKrullDim R ≠ 0) :
    Subsingleton (localFppfCohomology R ((fppfSheafLift _).obj (Ga _)) 0) :=
  have : IsReduced (Over.mk (𝟙 (Spec (.of R)))).left := inferInstanceAs (IsReduced (Spec (.of R)))
  fppfCohomologyWithSupport.subsingleton_zero_Ga_of_dense _
    (dense_compl_closedPointCloseds R hR)

/-- Over a reduced local ring of positive dimension, `H⁰_𝔪(R, 𝔾_m) = 0`. -/
theorem subsingleton_zero_Gm_of_ringKrullDim_ne_zero (hR : ringKrullDim R ≠ 0) :
    Subsingleton (localFppfCohomology R ((fppfSheafLift _).obj (Gm _)) 0) :=
  have : IsReduced (Over.mk (𝟙 (Spec (.of R)))).left := inferInstanceAs (IsReduced (Spec (.of R)))
  fppfCohomologyWithSupport.subsingleton_zero_Gm_of_dense _
    (dense_compl_closedPointCloseds R hR)

end

end localFppfCohomology

end TauCeti
