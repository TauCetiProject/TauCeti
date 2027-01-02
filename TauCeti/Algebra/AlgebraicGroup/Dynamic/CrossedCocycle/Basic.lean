/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Action
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Parabolic
public import TauCeti.Algebra.Group.End
public import TauCeti.GroupTheory.CrossedCocycle.Basic

/-!
# Dynamic limits of crossed cocycles

An action on the points of an affine group that comes from coordinate maps fixing a
cocharacter preserves its dynamic parabolic. The limit intertwines the restricted and
ambient actions. For Levi-valued cocycles, parabolic gauge reduces to Levi gauge.

Now let `Γ` act on an affine group `G` through automorphisms of its coordinate algebra, which do not
need to fix the cocharacter `λ`. The limit of a crossed cocycle `c` along `λ` is the limit of the
gauge transforms `λ(t) • c` as `t → 0`. It is again a crossed cocycle. If the action fixes `λ`, then
`c` has a limit along `λ` exactly when it has values in the dynamic parabolic subgroup `P(λ)`, and
the limit is the projection of `c` to the Levi subgroup `Z(λ)`.

## Main definitions

* `TauCeti.CrossedCocycle.IsCocharacterLimit`: the limit of a crossed cocycle along a cocharacter.

## Main results

* `MonoidHom.limit_restrictMulAut`: the limit intertwines the restricted and ambient actions.
* `MonoidHom.exists_levi_smul_eq_of_parabolic`: from parabolic gauge to Levi gauge.
* `TauCeti.CrossedCocycle.isCocharacterLimit_iff_exists_crossedCocycle`: the limit is the value at
  `t = 0` of a crossed cocycle over the affine line.
* `TauCeti.CrossedCocycle.exists_isCocharacterLimit`: the limit exists if the limit of each value
  exists.
* `TauCeti.CrossedCocycle.exists_isCocharacterLimit_iff_of_closure_range_eq_top`: the limit exists
  if the limits of the values at a family of generators of `Γ` exist.
* `TauCeti.CrossedCocycle.isCocharacterLimit_iff_of_comp_eq`: limits along a cocharacter fixed by
  the action.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  proof of Proposition VIII.3.2, dynamic limit step.
* B. Conrad, O. Gabber and G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open TauCeti TauCeti.Cocharacter

namespace MonoidHom

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
variable {A : Type*} [CommSemiring A] [Algebra R A]
variable {l : H →ₐc[R] LaurentPolynomial R}

section Action

variable {Γ : Type*} [MulOne Γ] (α : Γ →* MulAut (WithConv (H →ₐ[R] A)))
variable (φ : Γ → (H →ₐc[R] H)) (hφ : ∀ γ, l.comp (φ γ) = l)
variable (hα : ∀ γ x, α γ x = BialgHom.mapDomain (φ γ) x)

include hφ hα

/-- An action fixing the cocharacter preserves its dynamic parabolic. -/
theorem act_mem_parabolic (γ : Γ) {x : WithConv (H →ₐ[R] A)} (hx : x ∈ parabolic A l) :
    α γ x ∈ parabolic A l := by
  rw [hα]
  simpa only [hφ γ] using BialgHom.mapDomain_mem_parabolic (φ γ) l hx

end Action

variable {Γ : Type*} [Group Γ] (α : Γ →* MulAut (WithConv (H →ₐ[R] A)))
variable (φ : Γ → (H →ₐc[R] H)) (hφ : ∀ γ, l.comp (φ γ) = l)
variable (hα : ∀ γ x, α γ x = BialgHom.mapDomain (φ γ) x)


/-- The limit intertwines the parabolic action and the ambient action. -/
theorem limit_restrictMulAut (γ : Γ) (p : parabolic A l) :
    limit A l (α.restrictMulAut (parabolic A l) (act_mem_parabolic α φ hφ hα) γ p) =
      α γ (limit A l p) := by
  rw [hα, BialgHom.mapDomain_limit_of_comp_eq _ (hφ γ)]
  apply congrArg (limit A l)
  apply Subtype.ext
  rw [MonoidHom.restrictMulAut_apply_coe, hα]

/-- Two Levi-valued crossed cocycles related by parabolic gauge are related by Levi gauge. -/
theorem exists_levi_smul_eq_of_parabolic
    (c d : CrossedCocycle (α.restrictMulAut (parabolic A l) (act_mem_parabolic α φ hφ hα)))
    (hc : ∀ γ, (c γ).val ∈ levi A l) (hd : ∀ γ, (d γ).val ∈ levi A l)
    (p : parabolic A l) (hp : p • c = d) :
    ∃ q : parabolic A l, q.val ∈ levi A l ∧ q • c = d := by
  let q : parabolic A l := ⟨limit A l p, levi_le_parabolic (limit_mem_levi p)⟩
  refine ⟨q, limit_mem_levi p, CrossedCocycle.ext fun γ ↦ Subtype.ext ?_⟩
  have he := limit_restrictMulAut α φ hφ hα
  have h := CrossedCocycle.map_smul (limit A l) he p c
  rw [hp] at h
  have hγ := DFunLike.congr_fun h.symm γ
  rw [CrossedCocycle.smul_apply, CrossedCocycle.map_apply, CrossedCocycle.map_apply] at hγ
  rw [CrossedCocycle.smul_apply, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul,
    MonoidHom.restrictMulAut_apply_coe]
  exact (congrArg (fun z ↦ limit A l p * z * (α γ (limit A l p))⁻¹)
    (limit_of_mem_levi (hc γ)).symm).trans (hγ.trans (limit_of_mem_levi (hd γ)))

end MonoidHom

/-! ### Limits along a cocharacter -/

namespace TauCeti.CrossedCocycle

open WithConv BialgHom TauCeti.CommHopfAlgCat

universe u v

variable {k : Type u} [CommRing k] {Q : Type*} [Monoid Q] {H : _root_.CommHopfAlgCat.{v} k}
variable {ρ : Q →* CategoryTheory.Aut H} {A : Type*} [CommRing A] [Algebra k A]
variable {Γ : Type*} [Monoid Γ] {η : Γ →* Q} {l : H →ₐc[k] LaurentPolynomial k}
variable {c d d' : CrossedCocycle ((pointsAction ρ A).comp η)}

/-- The crossed cocycle `d` is the **limit of `c` along the cocharacter `λ`**: the gauge transforms
`λ(t) • c`, with the values `λ(t) c(γ) (γ • λ(t))⁻¹`, extend over `t = 0` and are equal to `d`
there. -/
def IsCocharacterLimit (l : H →ₐc[k] LaurentPolynomial k)
    (c d : CrossedCocycle ((pointsAction ρ A).comp η)) : Prop :=
  ∀ γ, ∃ F : WithConv (H →ₐ[k] Polynomial A),
    ofPolyPoint A F = genericPoint A l * constPoint A (c γ) *
      (pointsAction ρ (LaurentPolynomial A) (η γ) (genericPoint A l))⁻¹ ∧
    evalZeroPoint A F = d γ

theorem isCocharacterLimit_iff :
    IsCocharacterLimit l c d ↔ ∀ γ, ∃ F : WithConv (H →ₐ[k] Polynomial A),
      ofPolyPoint A F = genericPoint A l * constPoint A (c γ) *
        (pointsAction ρ (LaurentPolynomial A) (η γ) (genericPoint A l))⁻¹ ∧
      evalZeroPoint A F = d γ :=
  Iff.rfl

/-- The limit along a cocharacter is unique. -/
theorem IsCocharacterLimit.unique (h : IsCocharacterLimit l c d) (h' : IsCocharacterLimit l c d') :
    d = d' :=
  ext fun γ ↦ by
    obtain ⟨F, hF, hd⟩ := h γ
    obtain ⟨F', hF', hd'⟩ := h' γ
    rw [← hd, ← hd', ofPolyPoint_injective A (hF.trans hF'.symm)]

/-- The restriction along a homomorphism of monoids commutes with limits along cocharacters. -/
theorem IsCocharacterLimit.comap {Δ : Type*} [Monoid Δ] (h : IsCocharacterLimit l c d)
    (f : Δ →* Γ) : IsCocharacterLimit (η := η.comp f) l (c.comap f) (d.comap f) :=
  fun δ ↦ by simpa only [comap_apply, MonoidHom.comp_apply] using h (f δ)

/-- The gauge transforms `λ(t) • c` form a crossed cocycle with values in the points over
`A[T;T⁻¹]`. -/
private theorem exists_forall_apply_eq (l : H →ₐc[k] LaurentPolynomial k)
    (c : CrossedCocycle ((pointsAction ρ A).comp η)) :
    ∃ e : CrossedCocycle ((pointsAction ρ (LaurentPolynomial A)).comp η),
      ∀ γ, e γ = genericPoint A l * constPoint A (c γ) *
        (pointsAction ρ (LaurentPolynomial A) (η γ) (genericPoint A l))⁻¹ :=
  ⟨genericPoint A l • c.map (constPoint A) fun γ x ↦ by
    simpa only [MonoidHom.comp_apply, AlgHom.mapValue_apply, constPoint_apply] using
      mapValue_pointsAction ρ (IsScalarTower.toAlgHom k A (LaurentPolynomial A)) (η γ) x,
    fun γ ↦ by rw [smul_apply, map_apply, MonoidHom.comp_apply]⟩

private theorem ofPolyPoint_pointsAction (q : Q) (F : WithConv (H →ₐ[k] Polynomial A)) :
    ofPolyPoint A (pointsAction ρ (Polynomial A) q F) =
      pointsAction ρ (LaurentPolynomial A) q (ofPolyPoint A F) := by
  rw [ofPolyPoint_def, mapValue_pointsAction]

/-- If the gauge transforms `λ(t) • c` have values in the points over `A[X]`, then these values form
a crossed cocycle. -/
private theorem exists_crossedCocycle_apply_eq {F : Γ → WithConv (H →ₐ[k] Polynomial A)}
    (hF : ∀ γ, ofPolyPoint A (F γ) = genericPoint A l * constPoint A (c γ) *
      (pointsAction ρ (LaurentPolynomial A) (η γ) (genericPoint A l))⁻¹) :
    ∃ E : CrossedCocycle ((pointsAction ρ (Polynomial A)).comp η), ∀ γ, E γ = F γ := by
  obtain ⟨e, he⟩ := exists_forall_apply_eq l c
  have h (γ : Γ) : ofPolyPoint A (F γ) = e γ := (hF γ).trans (he γ).symm
  refine ⟨⟨F, fun γ δ ↦ ofPolyPoint_injective A ?_⟩, fun _ ↦ rfl⟩
  simpa only [map_mul, MonoidHom.comp_apply, ofPolyPoint_pointsAction, h] using e.apply_mul γ δ

/-- **The limit as a value of a crossed cocycle over the affine line.** The crossed cocycle `d` is
the limit of `c` along `λ` exactly when there is a crossed cocycle over `A[X]` that is `λ(t) • c`
for `t ≠ 0` and `d` for `t = 0`. -/
theorem isCocharacterLimit_iff_exists_crossedCocycle :
    IsCocharacterLimit l c d ↔
      ∃ E : CrossedCocycle ((pointsAction ρ (Polynomial A)).comp η), ∀ γ,
        ofPolyPoint A (E γ) = genericPoint A l * constPoint A (c γ) *
          (pointsAction ρ (LaurentPolynomial A) (η γ) (genericPoint A l))⁻¹ ∧
        evalZeroPoint A (E γ) = d γ := by
  refine ⟨fun h ↦ ?_, fun ⟨E, hE⟩ γ ↦ ⟨E γ, hE γ⟩⟩
  choose F hF hd using h
  obtain ⟨E, hE⟩ := exists_crossedCocycle_apply_eq hF
  exact ⟨E, fun γ ↦ by rw [hE]; exact ⟨hF γ, hd γ⟩⟩

/-- The limit along a cocharacter exists if the limit of each value exists. -/
theorem exists_isCocharacterLimit (h : ∀ γ, ∃ F : WithConv (H →ₐ[k] Polynomial A),
    ofPolyPoint A F = genericPoint A l * constPoint A (c γ) *
      (pointsAction ρ (LaurentPolynomial A) (η γ) (genericPoint A l))⁻¹) :
    ∃ d, IsCocharacterLimit l c d := by
  choose F hF using h
  obtain ⟨E, hE⟩ := exists_crossedCocycle_apply_eq hF
  refine ⟨E.map (evalZeroPoint A) fun γ x ↦ ?_, fun γ ↦ ⟨F γ, hF γ, by rw [map_apply, hE]⟩⟩
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, evalZeroPoint_def, mapValue_pointsAction]

/-- Let the family `x` generate the group `Γ`. A crossed cocycle has a limit along a cocharacter
exactly when the limits of its values at the members of `x` exist. -/
theorem exists_isCocharacterLimit_iff_of_closure_range_eq_top {Γ : Type*} [Group Γ] {η : Γ →* Q}
    {c : CrossedCocycle ((pointsAction ρ A).comp η)} {ι : Type*} {x : ι → Γ}
    (hx : Subgroup.closure (Set.range x) = ⊤) :
    (∃ d, IsCocharacterLimit l c d) ↔ ∀ i, ∃ F : WithConv (H →ₐ[k] Polynomial A),
      ofPolyPoint A F = genericPoint A l * constPoint A (c (x i)) *
        (pointsAction ρ (LaurentPolynomial A) (η (x i)) (genericPoint A l))⁻¹ := by
  refine ⟨fun ⟨_, hd⟩ i ↦ (isCocharacterLimit_iff.mp hd (x i)).imp fun _ ↦ And.left,
    fun h ↦ exists_isCocharacterLimit fun γ ↦ ?_⟩
  obtain ⟨e, he⟩ := exists_forall_apply_eq l c
  simp only [← he, ← MonoidHom.mem_range] at h ⊢
  have hact (q : Q) {y : WithConv (H →ₐ[k] LaurentPolynomial A)}
      (hy : y ∈ (ofPolyPoint (R := k) (H := H) A).range) :
      pointsAction ρ (LaurentPolynomial A) q y ∈ (ofPolyPoint (R := k) (H := H) A).range := by
    obtain ⟨F, rfl⟩ := hy
    exact ⟨_, ofPolyPoint_pointsAction q F⟩
  induction hx ▸ Subgroup.mem_top γ using Subgroup.closure_induction with
  | mem _ hγ => obtain ⟨i, rfl⟩ := hγ; exact h i
  | one => rw [e.apply_one]; exact one_mem _
  | mul γ δ _ _ hγ hδ => rw [e.apply_mul]; exact mul_mem hγ (hact (η γ) hδ)
  | inv γ _ hγ => rw [e.apply_inv]; exact hact (η γ⁻¹) (inv_mem hγ)

/-- **Limits along a cocharacter fixed by the action.** Such a limit exists exactly when the values
of the crossed cocycle are in the dynamic parabolic subgroup `P(λ)`, and then it is the composition
with the limit homomorphism of `P(λ)`. -/
theorem isCocharacterLimit_iff_of_comp_eq (hl : ∀ γ, l.comp ((ρ (η γ))⁻¹).asIso.hom.hom = l) :
    IsCocharacterLimit l c d ↔
      ∀ γ, ∃ h : c γ ∈ parabolic A l, limit A l ⟨c γ, h⟩ = d γ := by
  refine forall_congr' fun γ ↦ ?_
  have h : pointsAction ρ (LaurentPolynomial A) (η γ) (genericPoint A l) = genericPoint A l := by
    rw [pointsAction_apply, mapDomain_genericPoint, hl]
  rw [h, ← conjugate_apply]
  refine ⟨fun ⟨F, hF, hd⟩ ↦ ⟨mem_parabolic_of_eq hF, ?_⟩, fun ⟨hc, hd⟩ ↦
    ⟨extend A l ⟨c γ, hc⟩, ofPolyPoint_extend _, by rw [← limit_apply, hd]⟩⟩
  rw [limit_apply, extend_unique hF, hd]

/-- A crossed cocycle with values in the dynamic parabolic subgroup `P(λ)` of a cocharacter fixed by
the action has a limit along `λ`. -/
theorem exists_isCocharacterLimit_of_comp_eq
    (hl : ∀ γ, l.comp ((ρ (η γ))⁻¹).asIso.hom.hom = l) (hc : ∀ γ, c γ ∈ parabolic A l) :
    ∃ d, IsCocharacterLimit l c d :=
  exists_isCocharacterLimit fun γ ↦ by
    rw [pointsAction_apply, mapDomain_genericPoint, hl, ← conjugate_apply]
    exact mem_parabolic_iff.mp (hc γ)

end TauCeti.CrossedCocycle

end
