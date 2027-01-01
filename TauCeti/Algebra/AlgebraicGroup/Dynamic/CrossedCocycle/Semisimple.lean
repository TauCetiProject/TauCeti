/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Points
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CompleteReducibility.FiniteSubset
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CrossedCocycle.Basic
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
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

* `TauCeti.CrossedCocycle.IsSemisimple`: semisimple crossed cocycles.

## Main results

* `TauCeti.CrossedCocycle.isSemisimple_smul_iff`: invariance under gauge.
* `TauCeti.CrossedCocycle.isSemisimple_comap_iff`: restriction along a surjective homomorphism.
* `TauCeti.CrossedCocycle.exists_finset_forall_isSemisimple_comap_iff`: a finite subset of `Γ`
  determines if a crossed cocycle is semisimple.
* `TauCeti.CrossedCocycle.isSemisimple_iff_exists_smul_eq`: the criterion by limits.
* `TauCeti.CrossedCocycle.isSemisimple_iff_of_closure_range_eq_top`: in the criterion by limits, the
  values at a family of generators of `Γ` are enough.
* `TauCeti.CrossedCocycle.IsSemisimple.exists_smul_eq_limit`: the conjugacy with the projection to a
  Levi subgroup.
* `TauCeti.CrossedCocycle.isSemisimple_of_isCocomm`: the case of a commutative group `G`.
* `TauCeti.CrossedCocycle.isSemisimple_iff_isGCompletelyReducible_range`: the case of the trivial
  action.
* `TauCeti.CrossedCocycle.forall_exists_mem_unipotent_smul_eq_iff_isGCompletelyReducible_range`:
  for the trivial action, the criterion by limits is complete reducibility of the image, for every
  monoid `Q`.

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

universe u w

variable {k : Type u} [CommRing k] {Q : Type u} [Group Q] {H : _root_.CommHopfAlgCat.{u} k}
variable {ρ : Q →* Aut H}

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

/-- **Semisimplicity is determined by a finite subset.** Let `G = Spec H` be of finite type over a
Noetherian ring, and let `Γ` be an arbitrary group. For each crossed cocycle `c` of `Γ` with values
in `G(k)` there is a finite subset `S` of `Γ` such that, for each homomorphism `f` to `Γ` whose
image contains `S`, the restriction of `c` along `f` is semisimple if and only if `c` is. -/
theorem exists_finset_forall_isSemisimple_comap_iff [IsNoetherianRing k] [Algebra.FiniteType k H]
    (c : CrossedCocycle ((pointsAction ρ k).comp η)) :
    ∃ S : Finset Γ, ∀ {Δ : Type w} [Group Δ] (f : Δ →* Γ), ↑S ⊆ Set.range f →
      (IsSemisimple (η := η.comp f) (c.comap f) ↔ c.IsSemisimple) := by
  obtain ⟨S, hS⟩ := ((semidirectPoint ρ k).comp
    c.toSemidirectHom).exists_finset_forall_isGCompletelyReducible_map_iff
  refine ⟨S, fun f hf ↦ ?_⟩
  rw [isSemisimple_iff, isSemisimple_iff, ← hS f.range (by simpa using hf), toSemidirectHom_comap,
    ← MonoidHom.comp_assoc, MonoidHom.range_comp]

variable {l : H →ₐc[k] LaurentPolynomial k}

section Limit

variable {A : Type u} [CommRing A] [Algebra k A] {a b : CrossedCocycle ((pointsAction ρ A).comp η)}

/-- The limit of a crossed cocycle along a cocharacter of `G`, in terms of the homomorphisms to
`G ⋊ Q`: these are the limits of the values of the homomorphism along the same cocharacter. -/
theorem isCocharacterLimit_iff_limit_eq :
    IsCocharacterLimit l a b ↔ ∀ γ, ∃ h : semidirectPoint ρ A (a.toSemidirectHom γ) ∈
        parabolic A (l.comp (action ρ).coordinateInl.hom),
      limit A (l.comp (action ρ).coordinateInl.hom) ⟨_, h⟩ =
        semidirectPoint ρ A (b.toSemidirectHom γ) := by
  rw [isCocharacterLimit_iff]
  refine forall_congr' fun γ ↦ ⟨fun ⟨F, hF, hd⟩ ↦ ?_, fun ⟨h, hd⟩ ↦ ?_⟩
  · rw [← a.left_toSemidirectHom, ← a.right_toSemidirectHom] at hF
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
theorem IsCocharacterLimit.mul_inv_mem_unipotent (h : IsCocharacterLimit l a b) (γ : Γ) :
    a γ * (b γ)⁻¹ ∈ unipotent A l := by
  obtain ⟨hc, hd⟩ := isCocharacterLimit_iff_limit_eq.mp h γ
  have hx := mul_limit_inv_mem_unipotent hc
  have hinl : a.toSemidirectHom γ * (b.toSemidirectHom γ)⁻¹ =
      SemidirectProduct.inl (a γ * (b γ)⁻¹) := by
    ext1 <;> simp
  rwa [hd, ← map_inv, ← map_mul, hinl, semidirectPoint_inl,
    ← mem_unipotent_iff_of_surjective _ (action ρ).coordinateInl_surjective] at hx

end Limit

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

/-- **The criterion by limits on generators.** Let the family `x` generate `Γ`. A crossed cocycle
`c` is semisimple exactly when, for each cocharacter `λ` of `G` along which the values of `c` at all
members of `x` have limits, these limits are the values of the gauge transform of `c` by one point
of the dynamic unipotent subgroup `U(λ)`. -/
theorem isSemisimple_iff_of_closure_range_eq_top {ι : Type*} {x : ι → Γ}
    (hx : Subgroup.closure (Set.range x) = ⊤) :
    c.IsSemisimple ↔ ∀ (l : H →ₐc[k] LaurentPolynomial k)
      (F : ι → WithConv (H →ₐ[k] Polynomial k)),
      (∀ i, ofPolyPoint k (F i) = genericPoint k l * constPoint k (c (x i)) *
        (pointsAction ρ (LaurentPolynomial k) (η (x i)) (genericPoint k l))⁻¹) →
        ∃ u ∈ unipotent k l, ∀ i, (u • c) (x i) = evalZeroPoint k (F i) := by
  rw [isSemisimple_iff_exists_smul_eq]
  refine forall_congr' fun l ↦ ⟨fun h F hF ↦ ?_, fun h d hd ↦ ?_⟩
  · obtain ⟨d, hd⟩ :=
      (exists_isCocharacterLimit_iff_of_closure_range_eq_top hx).mpr fun i ↦ ⟨F i, hF i⟩
    obtain ⟨u, hu, rfl⟩ := h d hd
    refine ⟨u, hu, fun i ↦ ?_⟩
    obtain ⟨F', hF', hd'⟩ := isCocharacterLimit_iff.mp hd (x i)
    rw [← hd', ofPolyPoint_injective k (hF'.trans (hF i).symm)]
  · choose F hF hFd using fun i ↦ isCocharacterLimit_iff.mp hd (x i)
    obtain ⟨u, hu, hud⟩ := h F hF
    refine ⟨u, hu, ext_of_closure_eq_top hx ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (hud i).trans (hFd i)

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
  isSemisimple_iff_exists_smul_eq.mp h l 1 <| (isCocharacterLimit_iff_of_comp_eq hl).mpr fun γ ↦ by
    simpa only [one_apply] using mem_unipotent_iff.mp (hc γ)

/-- **Each crossed cocycle with values in a commutative affine group is semisimple**, for each
action. This applies to the parameters with values in a torus. -/
theorem isSemisimple_of_isCocomm [Coalgebra.IsCocomm k H]
    (c : CrossedCocycle ((pointsAction ρ k).comp η)) : c.IsSemisimple :=
  isSemisimple_iff_exists_smul_eq.mpr fun l d hd ↦ ⟨1, one_mem _, ext fun γ ↦ by
    have h := hd.mul_inv_mem_unipotent γ
    rw [unipotent_eq_bot, Subgroup.mem_bot, mul_inv_eq_one] at h
    rw [one_smul, h]⟩

/-- **The criterion by limits for the trivial action.** If `Γ` acts trivially on `G`, then a crossed
cocycle `c` is a homomorphism `φ : Γ → G(k)`. Each limit of `c` along a cocharacter `λ` of `G` is
the gauge transform of `c` by a point of `U(λ)` exactly when the image of `φ` is completely
reducible. The group through which `Γ` acts does not matter, so here it can be any monoid. -/
theorem forall_exists_mem_unipotent_smul_eq_iff_isGCompletelyReducible_range {Q : Type*} [Monoid Q]
    {ρ : Q →* Aut H} {η : Γ →* Q} {c : CrossedCocycle ((pointsAction ρ k).comp η)}
    (hρ : ρ.comp η = 1) {φ : Γ →* WithConv (H →ₐ[k] k)} (hφ : ∀ γ, c γ = φ γ) :
    (∀ (l : H →ₐc[k] LaurentPolynomial k) (d : CrossedCocycle ((pointsAction ρ k).comp η)),
      IsCocharacterLimit l c d → ∃ u ∈ unipotent k l, u • c = d) ↔
        φ.range.IsGCompletelyReducible := by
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
  rw [Subgroup.isGCompletelyReducible_iff_exists_unipotent_limit_eq_conj]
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

/-- **Trivial action.** If `Γ` acts trivially on `G`, then a crossed cocycle is a homomorphism
`φ : Γ → G(k)`, and it is semisimple exactly when the image of `φ` is completely reducible. -/
theorem isSemisimple_iff_isGCompletelyReducible_range (hρ : ρ.comp η = 1)
    {φ : Γ →* WithConv (H →ₐ[k] k)} (hφ : ∀ γ, c γ = φ γ) :
    c.IsSemisimple ↔ φ.range.IsGCompletelyReducible :=
  isSemisimple_iff_exists_smul_eq.trans
    (forall_exists_mem_unipotent_smul_eq_iff_isGCompletelyReducible_range hρ hφ)

end TauCeti.CrossedCocycle
