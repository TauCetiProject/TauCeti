/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Points
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CompleteReducibility
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Parabolic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.SemidirectProduct

/-!
# Semisimple crossed cocycles

Let a finite group `Q` act on an affine group `G = Spec H` over `k`, and let `η : Γ → Q` be a
homomorphism. A crossed cocycle `c` of `Γ` with values in `G(k)` is the same as a homomorphism `γ ↦
(c(γ), η(γ))` from `Γ` to `J(k)` over `η`, where `J = G ⋊ Q`. The crossed cocycle is **semisimple**
if the image of this homomorphism is a completely reducible subgroup of `J(k)`: each dynamic
parabolic subgroup `P(λ)` of `J` that contains the image has a Levi subgroup `Z(pλp⁻¹)`, with `p` in
`P(λ)`, that contains the image. If `G` is the dual group of a reductive group over a local field
and `Γ` is the Weil group, then this is the condition of semisimplicity on `L`-parameters.

The homomorphism `η` does not need to be surjective. All cocharacters `λ` of `J` are tested, and not
only those for which `P(λ)` projects onto `Q`.

The main theorem describes the condition in terms of `G` only. For a cocharacter `λ` of `G`, the
limit of `c` along `λ` is the limit of the gauge transforms `λ(t) • c` as `t → 0`. Then `c` is
semisimple exactly when each such limit is the gauge transform of `c` by a point of the dynamic
unipotent subgroup `U(λ)` of `G`.

If the action fixes `λ`, then `c` has a limit along `λ` exactly when it has values in the subgroup
`P(λ)` of `G`, and the limit is the projection of `c` to the Levi subgroup `Z(λ)`. So if a gauge
transform of a semisimple `c` has values in `P(λ)`, then it is conjugate to its projection to
`Z(λ)`.

As for complete reducibility, the definition uses the points over `k` only. It has its usual meaning
when `k` is an algebraically closed field and the identity component of `G` is reductive.

## Main definitions

* `TauCeti.CrossedCocycle.IsCocharacterLimit`: the limit of a crossed cocycle along a cocharacter.
* `TauCeti.CrossedCocycle.IsSemisimple`: semisimple crossed cocycles.

## Main results

* `TauCeti.CrossedCocycle.isSemisimple_smul_iff`: invariance under gauge.
* `TauCeti.CrossedCocycle.isSemisimple_comap_iff`: restriction along a surjective homomorphism.
* `TauCeti.CrossedCocycle.isSemisimple_iff_exists_smul_eq`: the criterion by limits.
* `TauCeti.CrossedCocycle.IsSemisimple.exists_smul_eq_limit`: the conjugacy with the projection to a
  Levi subgroup.
* `TauCeti.CrossedCocycle.isSemisimple_of_isCocomm`: the case of a commutative group `G`.
* `TauCeti.CrossedCocycle.isSemisimple_iff_isGCompletelyReducible_range`: the case of the trivial
  action.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.3.1 and Lemma VIII.3.3](https://arxiv.org/abs/2102.13459)
* M. Bate, B. Martin, G. Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161
  (2005), §6.
* A. Borel, *Automorphic L-functions*, §§3 and 8.
-/

public section

open CategoryTheory WithConv BialgHom TauCeti.Cocharacter TauCeti.CommHopfAlgCat
open TauCeti.ConstantGroup

namespace TauCeti.CrossedCocycle

universe u

variable {k : Type u} [CommRing k] {Q : Type u} [Group Q] {H : _root_.CommHopfAlgCat.{u} k}
variable {ρ : Q →* Aut H}

/-! ### Limits along a cocharacter -/

section Limit

variable {Γ : Type*} [Monoid Γ] {η : Γ →* Q} {l : H →ₐc[k] LaurentPolynomial k}
variable {c d d' : CrossedCocycle ((pointsAction ρ k).comp η)}

/-- The crossed cocycle `d` is the **limit of `c` along the cocharacter `λ`**: the gauge transforms
`λ(t) • c`, with the values `λ(t) c(γ) (γ • λ(t))⁻¹`, extend over `t = 0` and are equal to `d`
there.
-/
def IsCocharacterLimit (l : H →ₐc[k] LaurentPolynomial k)
    (c d : CrossedCocycle ((pointsAction ρ k).comp η)) : Prop :=
  ∀ γ, ∃ F : WithConv (H →ₐ[k] Polynomial k),
    ofPolyPoint k F = genericPoint k l * constPoint k (c γ) *
      (pointsAction ρ (LaurentPolynomial k) (η γ) (genericPoint k l))⁻¹ ∧
    evalZeroPoint k F = d γ

theorem isCocharacterLimit_iff :
    IsCocharacterLimit l c d ↔ ∀ γ, ∃ F : WithConv (H →ₐ[k] Polynomial k),
      ofPolyPoint k F = genericPoint k l * constPoint k (c γ) *
        (pointsAction ρ (LaurentPolynomial k) (η γ) (genericPoint k l))⁻¹ ∧
      evalZeroPoint k F = d γ :=
  Iff.rfl

/-- The limit along a cocharacter is unique. -/
theorem IsCocharacterLimit.unique (h : IsCocharacterLimit l c d) (h' : IsCocharacterLimit l c d') :
    d = d' :=
  ext fun γ ↦ by
    obtain ⟨F, hF, hd⟩ := h γ
    obtain ⟨F', hF', hd'⟩ := h' γ
    rw [← hd, ← hd', ofPolyPoint_injective k (hF.trans hF'.symm)]

/-- The limit along a cocharacter exists if the limit of each value exists. -/
theorem exists_isCocharacterLimit (h : ∀ γ, ∃ F : WithConv (H →ₐ[k] Polynomial k),
    ofPolyPoint k F = genericPoint k l * constPoint k (c γ) *
      (pointsAction ρ (LaurentPolynomial k) (η γ) (genericPoint k l))⁻¹) :
    ∃ d, IsCocharacterLimit l c d := by
  choose F hF using h
  have hmul (γ δ : Γ) :
      F (γ * δ) = F γ * pointsAction ρ (Polynomial k) (η γ) (F δ) := by
    apply ofPolyPoint_injective k
    have hconst : constPoint k (pointsAction ρ k (η γ) (c δ)) =
        pointsAction ρ (LaurentPolynomial k) (η γ) (constPoint k (c δ)) := by
      simpa only [AlgHom.mapValue_apply, constPoint_apply] using
        mapValue_pointsAction ρ (IsScalarTower.toAlgHom k k (LaurentPolynomial k)) (η γ) (c δ)
    have hpoly : ofPolyPoint k (pointsAction ρ (Polynomial k) (η γ) (F δ)) =
        pointsAction ρ (LaurentPolynomial k) (η γ) (ofPolyPoint k (F δ)) := by
      rw [ofPolyPoint_def, mapValue_pointsAction]
    rw [map_mul, hpoly, hF, hF, hF, c.apply_mul, map_mul, MonoidHom.comp_apply, hconst]
    simp [mul_assoc]
  refine ⟨⟨fun γ ↦ evalZeroPoint k (F γ), fun γ δ ↦ ?_⟩, fun γ ↦ ⟨F γ, hF γ, rfl⟩⟩
  rw [hmul, map_mul, MonoidHom.comp_apply, evalZeroPoint_def, mapValue_pointsAction]

/-- **Limits along a cocharacter fixed by the action.** Such a limit exists exactly when the values
of the crossed cocycle are in the dynamic parabolic subgroup `P(λ)`, and then it is the composition
with the limit homomorphism of `P(λ)`. -/
theorem isCocharacterLimit_iff_of_comp_eq (hl : ∀ γ, l.comp ((ρ (η γ))⁻¹).asIso.hom.hom = l) :
    IsCocharacterLimit l c d ↔
      ∀ γ, ∃ h : c γ ∈ parabolic k l, limit k l ⟨c γ, h⟩ = d γ := by
  refine forall_congr' fun γ ↦ ?_
  have h : pointsAction ρ (LaurentPolynomial k) (η γ) (genericPoint k l) = genericPoint k l := by
    rw [pointsAction_apply, mapDomain_genericPoint, hl]
  rw [h, ← conjugate_apply]
  refine ⟨fun ⟨F, hF, hd⟩ ↦ ⟨mem_parabolic_of_eq hF, ?_⟩, fun ⟨hc, hd⟩ ↦
    ⟨extend k l ⟨c γ, hc⟩, ofPolyPoint_extend _, by rw [← limit_apply, hd]⟩⟩
  rw [limit_apply, extend_unique hF, hd]

/-- A crossed cocycle with values in the dynamic parabolic subgroup `P(λ)` of a cocharacter fixed by
the action has a limit along `λ`. -/
theorem exists_isCocharacterLimit_of_comp_eq
    (hl : ∀ γ, l.comp ((ρ (η γ))⁻¹).asIso.hom.hom = l) (hc : ∀ γ, c γ ∈ parabolic k l) :
    ∃ d, IsCocharacterLimit l c d :=
  exists_isCocharacterLimit fun γ ↦ by
    rw [pointsAction_apply, mapDomain_genericPoint, hl, ← conjugate_apply]
    exact mem_parabolic_iff.mp (hc γ)

end Limit

/-! ### Semisimple crossed cocycles -/

section Semisimple

variable [Finite Q] {Γ : Type*} [Group Γ] {η : Γ →* Q}
variable {c d : CrossedCocycle ((pointsAction ρ k).comp η)}

/-- A crossed cocycle `c` with values in `G(k)` is **semisimple** if the image of the homomorphism
`γ ↦ (c(γ), η(γ))` from `Γ` to the points of `G ⋊ Q` is completely reducible: each dynamic parabolic
subgroup of `G ⋊ Q` that contains the image has a Levi subgroup that contains it. -/
def IsSemisimple (c : CrossedCocycle ((pointsAction ρ k).comp η)) : Prop :=
  ((semidirectPoint ρ k).comp c.toSemidirectHom).range.IsGCompletelyReducible

theorem isSemisimple_iff : c.IsSemisimple ↔
    ((semidirectPoint ρ k).comp c.toSemidirectHom).range.IsGCompletelyReducible :=
  Iff.rfl

/-- **Semisimplicity is invariant under gauge.** -/
@[simp]
theorem isSemisimple_smul_iff (g : WithConv (H →ₐ[k] k)) :
    (g • c).IsSemisimple ↔ c.IsSemisimple := by
  have h : (semidirectPoint ρ k).comp (g • c).toSemidirectHom =
      (MulAut.conj (semidirectPoint ρ k (SemidirectProduct.inl g)) : _ →* _).comp
        ((semidirectPoint ρ k).comp c.toSemidirectHom) :=
    MonoidHom.ext fun γ ↦ by
      simp only [MonoidHom.comp_apply, toSemidirectHom_smul, map_mul, map_inv,
        MonoidHom.coe_ofClass, MulAut.conj_apply]
  rw [isSemisimple_iff, h, MonoidHom.range_comp,
    Subgroup.isGCompletelyReducible_map_conj_iff, isSemisimple_iff]

/-- Restriction along a surjective homomorphism preserves and detects semisimplicity. -/
theorem isSemisimple_comap_iff {Δ : Type*} [Group Δ] {f : Δ →* Γ} (hf : Function.Surjective f) :
    IsSemisimple (η := η.comp f) (c.comap f) ↔ c.IsSemisimple := by
  rw [isSemisimple_iff, toSemidirectHom_comap, ← MonoidHom.comp_assoc,
    MonoidHom.range_comp_of_surjective _ _ hf, isSemisimple_iff]

variable {l : H →ₐc[k] LaurentPolynomial k}

/-- The limit of a crossed cocycle along a cocharacter of `G`, in terms of the homomorphisms to
`G ⋊ Q`: these are the limits of the values of the homomorphism along the same cocharacter. -/
theorem isCocharacterLimit_iff_limit_eq :
    IsCocharacterLimit l c d ↔ ∀ γ, ∃ h : semidirectPoint ρ k (c.toSemidirectHom γ) ∈
        parabolic k (l.comp (action ρ).coordinateInl.hom),
      limit k (l.comp (action ρ).coordinateInl.hom) ⟨_, h⟩ =
        semidirectPoint ρ k (d.toSemidirectHom γ) := by
  refine forall_congr' fun γ ↦ ⟨fun ⟨F, hF, hd⟩ ↦ ?_, fun ⟨h, hd⟩ ↦ ?_⟩
  · rw [← c.left_toSemidirectHom, ← c.right_toSemidirectHom] at hF
    refine ⟨semidirectPoint_mem_parabolic_iff.mpr ⟨F, hF⟩, ?_⟩
    rw [limit_semidirectPoint hF, hd]
    congr 1
    ext1 <;> simp [-SemidirectProduct.mk_eq_inl_mul_inr]
  · obtain ⟨F, hF⟩ := semidirectPoint_mem_parabolic_iff.mp h
    rw [limit_semidirectPoint hF] at hd
    refine ⟨F, by simpa using hF, ?_⟩
    simpa using left_eq_of_semidirectPoint_eq ρ hd

/-- A crossed cocycle and its limit along a cocharacter `λ` differ by values in the dynamic
unipotent subgroup `U(λ)`. -/
theorem IsCocharacterLimit.mul_inv_mem_unipotent (h : IsCocharacterLimit l c d) (γ : Γ) :
    c γ * (d γ)⁻¹ ∈ unipotent k l := by
  obtain ⟨hc, hd⟩ := isCocharacterLimit_iff_limit_eq.mp h γ
  have hx := mul_limit_inv_mem_unipotent hc
  have hinl : c.toSemidirectHom γ * (d.toSemidirectHom γ)⁻¹ =
      SemidirectProduct.inl (c γ * (d γ)⁻¹) := by
    ext1 <;> simp
  rwa [hd, ← map_inv, ← map_mul, hinl, semidirectPoint_inl,
    ← mem_unipotent_iff_of_surjective _ (coordinateInl_surjective ρ)] at hx

/-- **The criterion by limits of crossed cocycles.** A crossed cocycle `c` is semisimple exactly
when each limit of `c` along a cocharacter `λ` of `G` is the gauge transform of `c` by a point of
the dynamic unipotent subgroup `U(λ)`. -/
theorem isSemisimple_iff_exists_smul_eq :
    c.IsSemisimple ↔ ∀ (l : H →ₐc[k] LaurentPolynomial k)
      (d : CrossedCocycle ((pointsAction ρ k).comp η)), IsCocharacterLimit l c d →
        ∃ u ∈ unipotent k l, u • c = d := by
  have hconj (u : WithConv (H →ₐ[k] k)) (γ : Γ) :
      BialgHom.mapDomain (action ρ).coordinateInl.hom u *
          semidirectPoint ρ k (c.toSemidirectHom γ) *
          (BialgHom.mapDomain (action ρ).coordinateInl.hom u)⁻¹ =
        semidirectPoint ρ k ((u • c).toSemidirectHom γ) := by
    rw [← semidirectPoint_inl, toSemidirectHom_smul, map_mul, map_mul, map_inv]
  rw [isSemisimple_iff, Subgroup.isGCompletelyReducible_iff_exists_unipotent_limit_eq_conj]
  refine ⟨fun h l d hd ↦ ?_, fun h L hL ↦ ?_⟩
  · rw [isCocharacterLimit_iff_limit_eq] at hd
    obtain ⟨u', hu', hlim⟩ := h (l.comp (action ρ).coordinateInl.hom) (by
      rintro _ ⟨γ, rfl⟩
      exact (hd γ).1)
    rw [unipotent_comp_coordinateInl] at hu'
    obtain ⟨u, hu, rfl⟩ := hu'
    refine ⟨u, hu, ext fun γ ↦ ?_⟩
    have hγ := (hconj u γ).symm.trans ((hlim _ ⟨γ, rfl⟩).symm.trans (hd γ).2)
    simpa only [left_toSemidirectHom] using left_eq_of_semidirectPoint_eq ρ hγ
  · obtain ⟨l, rfl⟩ := (cocharacter_comp_coordinateInl_bijective ρ).2 L
    have hc (γ : Γ) := semidirectPoint_mem_parabolic_iff.mp (hL ⟨γ, rfl⟩)
    simp only [left_toSemidirectHom, right_toSemidirectHom] at hc
    obtain ⟨d, hd⟩ := exists_isCocharacterLimit hc
    obtain ⟨u, hu, rfl⟩ := h l d hd
    refine ⟨_, mapDomain_mem_unipotent (action ρ).coordinateInl.hom l hu, ?_⟩
    rintro _ ⟨γ, rfl⟩
    exact (isCocharacterLimit_iff_limit_eq.mp hd γ).2.trans (hconj u γ).symm

/-- **Limits in a parabolic subgroup stable under the action.** Let `c` be semisimple and let `λ` be
a cocharacter that the action fixes. If a gauge transform `g • c` has values in `P(λ)`, then it is
conjugate by a point of `U(λ)` to its projection to the Levi subgroup `Z(λ)`. -/
theorem IsSemisimple.exists_smul_eq_limit (h : c.IsSemisimple)
    (hl : ∀ γ, l.comp ((ρ (η γ))⁻¹).asIso.hom.hom = l) {g : WithConv (H →ₐ[k] k)}
    (hg : ∀ γ, (g • c) γ ∈ parabolic k l) :
    ∃ u ∈ unipotent k l, ∀ γ, (u • g • c) γ = limit k l ⟨(g • c) γ, hg γ⟩ := by
  obtain ⟨d, hd⟩ := exists_isCocharacterLimit_of_comp_eq hl hg
  obtain ⟨u, hu, hud⟩ := isSemisimple_iff_exists_smul_eq.mp ((isSemisimple_smul_iff g).mpr h) l d hd
  exact ⟨u, hu, fun γ ↦ by rw [hud, ((isCocharacterLimit_iff_of_comp_eq hl).mp hd γ).2]⟩

/-- Let `c` be semisimple and let `λ` be a cocharacter that the action fixes. If `c` has values in
the dynamic unipotent subgroup `U(λ)`, then `c` is gauge equivalent to the unit crossed cocycle. -/
theorem IsSemisimple.exists_smul_eq_one (h : c.IsSemisimple)
    (hl : ∀ γ, l.comp ((ρ (η γ))⁻¹).asIso.hom.hom = l) (hc : ∀ γ, c γ ∈ unipotent k l) :
    ∃ u ∈ unipotent k l, u • c = 1 :=
  isSemisimple_iff_exists_smul_eq.mp h l 1 <| (isCocharacterLimit_iff_of_comp_eq hl).mpr fun γ ↦
    mem_unipotent_iff.mp (hc γ)

/-- **Each crossed cocycle with values in a commutative affine group is semisimple**, for each
action. This applies to the parameters with values in a torus. -/
theorem isSemisimple_of_isCocomm [Coalgebra.IsCocomm k H]
    (c : CrossedCocycle ((pointsAction ρ k).comp η)) : c.IsSemisimple :=
  isSemisimple_iff_exists_smul_eq.mpr fun l d hd ↦ ⟨1, one_mem _, ext fun γ ↦ by
    have h := hd.mul_inv_mem_unipotent γ
    rw [unipotent_eq_bot, Subgroup.mem_bot, mul_inv_eq_one] at h
    rw [one_smul, h]⟩

/-- **Trivial action.** If `Γ` acts trivially on `G`, then a crossed cocycle is a homomorphism
`φ : Γ → G(k)`, and it is semisimple exactly when the image of `φ` is completely reducible. -/
theorem isSemisimple_iff_isGCompletelyReducible_range (hρ : ρ.comp η = 1)
    {φ : Γ →* WithConv (H →ₐ[k] k)} (hφ : ∀ γ, c γ = φ γ) :
    c.IsSemisimple ↔ φ.range.IsGCompletelyReducible := by
  have hρ' (γ : Γ) : ρ (η γ) = 1 := DFunLike.congr_fun hρ γ
  have hl (l : H →ₐc[k] LaurentPolynomial k) (γ : Γ) :
      l.comp ((ρ (η γ))⁻¹).asIso.hom.hom = l := by
    ext
    simp [hρ']
  have hsmul (u : WithConv (H →ₐ[k] k)) (γ : Γ) : (u • c) γ = u * φ γ * u⁻¹ := by
    have hu : pointsAction ρ k (η γ) u = u := by
      ext
      simp [hρ']
    simp [hu, hφ]
  rw [isSemisimple_iff_exists_smul_eq,
    Subgroup.isGCompletelyReducible_iff_exists_unipotent_limit_eq_conj]
  refine forall_congr' fun l ↦ ⟨fun h hΓ ↦ ?_, fun h d hd ↦ ?_⟩
  · obtain ⟨d, hd⟩ := exists_isCocharacterLimit_of_comp_eq (c := c) (hl l) fun γ ↦
      hφ γ ▸ hΓ ⟨γ, rfl⟩
    obtain ⟨u, hu, rfl⟩ := h d hd
    refine ⟨u, hu, ?_⟩
    rintro _ ⟨γ, rfl⟩
    obtain ⟨hc, hlim⟩ := (isCocharacterLimit_iff_of_comp_eq (hl l)).mp hd γ
    simpa only [hφ, hsmul] using hlim
  · rw [isCocharacterLimit_iff_of_comp_eq (hl l)] at hd
    simp only [hφ] at hd
    obtain ⟨u, hu, hlim⟩ := h (by rintro _ ⟨γ, rfl⟩; exact (hd γ).1)
    exact ⟨u, hu, ext fun γ ↦ by rw [hsmul, ← (hd γ).2, hlim _ ⟨γ, rfl⟩]⟩

end Semisimple

end TauCeti.CrossedCocycle
