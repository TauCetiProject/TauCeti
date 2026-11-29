/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Slice
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.Complemented
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Restrict
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ConvexHull
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.NormalForm
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Convexity of torus moment maps

Let a compact commutative Lie group `G`, such as a torus, act smoothly on a compact connected
symplectic manifold `(M, σ)` without boundary, preserving `σ`, with moment map `μ : M → 𝔤*`. This
file proves the convexity theorem of Atiyah and Guillemin–Sternberg, together with the
connectedness of the fibres of `μ`:

* the image of `μ` is convex (`TauCeti.SmoothTwoForm.IsMomentMap.convex_range`);
* every fibre of `μ` is connected
  (`TauCeti.SmoothTwoForm.IsMomentMap.isPreconnected_preimage_singleton`);
* if `G` is connected, the image of `μ` is the convex hull of the images of the fixed points
  (`TauCeti.SmoothTwoForm.IsMomentMap.range_eq_convexHull_image_fixedPoints`), a convex polytope
  since these images are finitely many
  (`TauCeti.SmoothTwoForm.IsMomentMap.finite_image_fixedPoints`).

No assumption on the isotropy of the action is made: the action may have points whose isotropy
algebra is neither `0` nor `𝔤`, and it need not be effective.

The global statements follow from the local-to-global principle of Condevaux–Dazord–Molino and
Hilgert–Neeb–Plank (`IsProperMap.convex_range_of_isConvexChart`) once every point of `M` lies in a
convexity chart of `μ` (`TauCeti.SmoothTwoForm.IsMomentMap.exists_isConvexChart`). Such a chart
comes from the local normal form of `μ` near the orbit of a point `x`. The stabilizer `G_x` is a
compact commutative Lie group, by the closed-subgroup theorem, whose Lie algebra is the isotropy
algebra `𝔤_x`. The weight normal form of `G_x` at its fixed point `x`
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightModelChart`) gives symplectic coordinates
`z ∈ ℂⁿ` at `x` in which `μ` restricted to `𝔤_x` is `μ(x) - ½ Σₖ |zₖ|² βₖ`, for the weights
`βₖ ∈ 𝔤_x*` of `G_x`. For a left inverse `P` of the inclusion `ι : 𝔤_x → 𝔤`, this reads

`μ = μ(x) + a - ½ Σ_{βₖ ≠ 0} |zₖ|² (βₖ ∘ P)`, with `a = (μ - μ(x)) ∘ (1 - ι P)`

in the annihilator `𝔤_x⁰` of `𝔤_x`, which meets the span of the weights `βₖ ∘ P` trivially. The
orbit directions `ξ_M(x)` are fixed by `G_x`, since `G` is commutative, so they have no
coordinates of nonzero weight. Hence `dμ_x`, which is onto `𝔤_x⁰`, vanishes on the coordinates
of nonzero weight, and the inverse function theorem completes `(a, z_{βₖ ≠ 0})` to a chart of `M`
at `x`. In this chart `μ` is the slice model of
`TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Slice`, whose convexity charts transport to
`M`.

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `exists_isConvexChart`: every point lies in a convexity chart of a moment map of a compact
  commutative Lie group.
* `convex_range`, `isPreconnected_preimage_singleton`: the image of the moment map on a compact
  connected manifold is convex and its fibres are connected.
* `range_eq_convexHull_image_fixedPoints`: for a torus, the image is the convex hull of the images
  of the fixed points.

## References

* M. F. Atiyah, *Convexity and commuting Hamiltonians*, Bull. London Math. Soc. 14 (1982), 1–15.
* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping*, Invent. Math. 67
  (1982), 491–513.
* J. Hilgert, K.-H. Neeb and W. Plank, *Symplectic convexity theorems and coadjoint orbits*,
  Compositio Math. 94 (1994), 129–180, Theorem 3.10 (the local-to-global principle) and
  Theorem 4.1 (the local cones of a moment map).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Theorem 27.1.
-/

public section

open Filter Function Set Topology
open scoped Manifold ContDiff

namespace TauCeti

/-! ### Coordinates on a set of planes -/

section Coordinates

variable {n : ℕ} (s : Finset (Fin n))

/-- The coordinates `zₖ`, `k ∈ s`, of `ℂⁿ = ℝⁿ × ℝⁿ`. -/
private noncomputable def finsetCoord :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      EuclideanSpace ℝ s × EuclideanSpace ℝ s :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (WithLp.toLp 2 fun k ↦ v.1 k.val, WithLp.toLp 2 fun k ↦ v.2 k.val)
      map_add' := fun v w ↦ by ext <;> simp
      map_smul' := fun c v ↦ by ext <;> simp }

private theorem finsetCoord_apply_fst (v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (k : s) : (finsetCoord s v).1 k = v.1 k.val :=
  (rfl)

private theorem finsetCoord_apply_snd (v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (k : s) : (finsetCoord s v).2 k = v.2 k.val :=
  (rfl)

/-- The extension by zero of a vector given in the coordinates `zₖ`, `k ∈ s`. -/
private def extendFinsetCoord (z : EuclideanSpace ℝ s × EuclideanSpace ℝ s) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (WithLp.toLp 2 fun k ↦ if h : k ∈ s then z.1 ⟨k, h⟩ else 0,
    WithLp.toLp 2 fun k ↦ if h : k ∈ s then z.2 ⟨k, h⟩ else 0)

private theorem finsetCoord_extendFinsetCoord (z : EuclideanSpace ℝ s × EuclideanSpace ℝ s) :
    finsetCoord s (extendFinsetCoord s z) = z := by
  ext k <;> simp [finsetCoord_apply_fst, finsetCoord_apply_snd, extendFinsetCoord, k.property]

private theorem extendFinsetCoord_apply_of_notMem (z : EuclideanSpace ℝ s × EuclideanSpace ℝ s)
    {k : Fin n} (hk : k ∉ s) :
    (extendFinsetCoord s z).1 k = 0 ∧ (extendFinsetCoord s z).2 k = 0 := by
  simp [extendFinsetCoord, hk]

/-- The weight model moment map only sees the coordinates of nonzero weight: if `βₖ = 0` for
`k ∉ s`, then `μ_β` composed with a linear map `P` is the weight model moment map of the weights
`βₖ ∘ P`, `k ∈ s`, read in the coordinates `zₖ`, `k ∈ s`. -/
private theorem weightMomentMap_comp_eq {𝔥 𝔱 : Type*} [NormedAddCommGroup 𝔥] [NormedSpace ℝ 𝔥]
    [NormedAddCommGroup 𝔱] [NormedSpace ℝ 𝔱] {β : Fin n → StrongDual ℝ 𝔥}
    (hs : ∀ k ∉ s, β k = 0) (P : 𝔱 →L[ℝ] 𝔥)
    (v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (weightMomentMap β v).comp P =
      weightMomentMap (fun k : s ↦ (β k).comp P) (finsetCoord s v) := by
  ext ξ
  simp only [ContinuousLinearMap.comp_apply, weightMomentMap_apply, finsetCoord_apply_fst,
    finsetCoord_apply_snd]
  rw [Finset.sum_coe_sort s fun k ↦ (β k) (P ξ) * (v.1 k ^ 2 + v.2 k ^ 2),
    Finset.sum_subset (Finset.subset_univ s) fun k _ hk ↦ by simp [hs k hk]]

end Coordinates

/-! ### Charts reading a map as the slice model -/

section Model

variable {𝔱 𝔥 : Type*} [NormedAddCommGroup 𝔱] [NormedSpace ℝ 𝔱] [NormedAddCommGroup 𝔥]
  [NormedSpace ℝ 𝔥]

/-- The transpose `ν ↦ ν ∘ ι` of `ι` on continuous duals: `ContinuousLinearMap.precomp` with its
ring homomorphisms fixed to the identity of `ℝ`, so that its kernel and range elaborate. -/
private noncomputable def dualRestrict (ι : 𝔥 →L[ℝ] 𝔱) : StrongDual ℝ 𝔱 →L[ℝ] StrongDual ℝ 𝔥 :=
  ContinuousLinearMap.precomp ℝ ι

private theorem dualRestrict_apply (ι : 𝔥 →L[ℝ] 𝔱) (ν : StrongDual ℝ 𝔱) :
    dualRestrict ι ν = ν.comp ι :=
  (rfl)

/-- For `P ∘ ι = id`, the covectors vanishing on the image of `ι` meet the covectors factoring
through `P` trivially. -/
private theorem disjoint_ker_dualRestrict_span {κ : Type*} {ι : 𝔥 →L[ℝ] 𝔱} {P : 𝔱 →L[ℝ] 𝔥}
    (hP : P.comp ι = .id ℝ 𝔥) (γ : κ → StrongDual ℝ 𝔥) :
    Disjoint (dualRestrict ι).ker (Submodule.span ℝ (range fun k ↦ (γ k).comp P)) := by
  rw [Submodule.disjoint_def]
  intro ν hν hspan
  have hle : Submodule.span ℝ (range fun k ↦ (γ k).comp P) ≤ (dualRestrict P).range :=
    Submodule.span_le.2 fun _ ⟨k, hk⟩ ↦ ⟨γ k, hk⟩
  obtain ⟨l, rfl⟩ := hle hspan
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, dualRestrict_apply,
    ContinuousLinearMap.comp_assoc, hP, ContinuousLinearMap.comp_id] at hν
  simp [dualRestrict_apply, hν]

/-- For `P ∘ ι = id`, the projection `ξ ↦ ξ - ι (P ξ)` of `𝔱` onto the kernel of `P`, along the
image of `ι`. -/
private noncomputable def kerProj {ι : 𝔥 →L[ℝ] 𝔱} {P : 𝔱 →L[ℝ] 𝔥} (hP : P.comp ι = .id ℝ 𝔥) :
    𝔱 →L[ℝ] P.ker :=
  (ContinuousLinearMap.id ℝ 𝔱 - ι.comp P).codRestrict _ fun ξ ↦ by
    have h : P (ι (P ξ)) = P ξ := congr($hP (P ξ))
    simp [h]

private theorem coe_kerProj_apply {ι : 𝔥 →L[ℝ] 𝔱} {P : 𝔱 →L[ℝ] 𝔥} (hP : P.comp ι = .id ℝ 𝔥)
    (ξ : 𝔱) : (kerProj hP ξ : 𝔱) = ξ - ι (P ξ) :=
  (rfl)

private theorem kerProj_comp {ι : 𝔥 →L[ℝ] 𝔱} {P : 𝔱 →L[ℝ] 𝔥} (hP : P.comp ι = .id ℝ 𝔥) :
    (kerProj hP).comp ι = 0 := by
  ext η
  have h : P (ι η) = η := congr($hP η)
  simp [coe_kerProj_apply, h]

/-- For `P ∘ ι = id`, the covectors vanishing on the image of `ι` are the covectors of the kernel
of `P`, extended along the projection `kerProj`. -/
private noncomputable def kerDualHomeomorph {ι : 𝔥 →L[ℝ] 𝔱} {P : 𝔱 →L[ℝ] 𝔥}
    (hP : P.comp ι = .id ℝ 𝔥) : StrongDual ℝ P.ker ≃ₜ (dualRestrict ι).ker :=
  (ContinuousLinearEquiv.ofContinuousLinearMap
    ((dualRestrict (kerProj hP)).codRestrict _ fun l ↦ by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, dualRestrict_apply, dualRestrict_apply,
        ContinuousLinearMap.comp_assoc, kerProj_comp, ContinuousLinearMap.comp_zero])
    ((dualRestrict P.ker.subtypeL).comp (Submodule.subtypeL _))
    (by
      ext ν ξ
      have hν : (ν : StrongDual ℝ 𝔱).comp ι = 0 := ν.property
      simpa [dualRestrict_apply, coe_kerProj_apply] using congr($hν (P ξ)))
    (by
      ext l ⟨m, hm⟩
      have hm' : P m = 0 := hm
      simp only [ContinuousLinearMap.coe_comp, comp_apply, Submodule.subtypeL_apply,
        ContinuousLinearMap.coe_codRestrict_apply, dualRestrict_apply,
        ContinuousLinearMap.id_apply]
      congr 1
      ext
      simp [coe_kerProj_apply, hm'])).toHomeomorph

private theorem coe_kerDualHomeomorph_dualRestrict {ι : 𝔥 →L[ℝ] 𝔱} {P : 𝔱 →L[ℝ] 𝔥}
    (hP : P.comp ι = .id ℝ 𝔥) (ν : StrongDual ℝ 𝔱) :
    (kerDualHomeomorph hP (dualRestrict P.ker.subtypeL ν) : StrongDual ℝ 𝔱) =
      ν - (ν.comp ι).comp P := by
  ext ξ
  simp [kerDualHomeomorph, dualRestrict_apply, coe_kerProj_apply]

variable {n : ℕ}

/-- The derivative of the slice coordinates `(a, z)` is onto `(ker P)* × ℂ^s`: the covector part
`D` is onto the annihilator of the image of `ι` and vanishes on the vectors supported in `s`. -/
private theorem range_prod_eq_top {ι : 𝔥 →L[ℝ] 𝔱} {P : 𝔱 →L[ℝ] 𝔥} (hP : P.comp ι = .id ℝ 𝔥)
    {s : Finset (Fin n)}
    {D : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] StrongDual ℝ 𝔱}
    (hrange : ∀ ν : StrongDual ℝ 𝔱, ν.comp ι = 0 → ∃ v, D v = ν)
    (hvan : ∀ w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      (∀ k ∉ s, w.1 k = 0 ∧ w.2 k = 0) → D w = 0) :
    (((dualRestrict P.ker.subtypeL).comp D).prod (finsetCoord s)).range = ⊤ := by
  rw [LinearMap.range_eq_top]
  rintro ⟨l, z⟩
  set a := kerDualHomeomorph hP l
  obtain ⟨v, hv⟩ := hrange a a.property
  have hl : dualRestrict P.ker.subtypeL a = l := (kerDualHomeomorph hP).left_inv l
  have h0 (z) : D (extendFinsetCoord s z) = 0 :=
    hvan _ fun _ hk ↦ extendFinsetCoord_apply_of_notMem s z hk
  refine ⟨v - extendFinsetCoord s (finsetCoord s v) + extendFinsetCoord s z, ?_⟩
  rw [map_add, map_sub]
  refine Prod.ext ?_ ?_
  · simp [h0, hv, hl]
  · simp [finsetCoord_extendFinsetCoord]

/-- **Convexity charts from a chart reading a map as the slice model.** Let `ι : 𝔥 → 𝔱` be
injective and let `ψ` be a chart of `X` at `x` with values in `ℂⁿ`, `ψ x = 0`, in which
`(f - f(x)) ∘ ι` is the weight model moment map `μ_β` of weights `βₖ ∈ 𝔥*`. Suppose that
`f ∘ ψ⁻¹` has strict derivative `D` at `0`, that `D` is onto the annihilator of the image of `ι`,
and that `D` vanishes on the vectors whose coordinates of weight zero vanish. Then `x` lies in a
convexity chart of `f`. -/
private theorem exists_isConvexChart_of_comp_eq_weightMomentMap [FiniteDimensional ℝ 𝔱]
    {X : Type*} [TopologicalSpace X]
    {ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} {x : X}
    (hx : x ∈ ψ.source) (hψx : ψ x = 0) {f : X → StrongDual ℝ 𝔱} {ι : 𝔥 →L[ℝ] 𝔱}
    (hι : Injective ι) {β : Fin n → StrongDual ℝ 𝔥}
    (hf : ∀ y ∈ ψ.source, (f y - f x).comp ι = weightMomentMap β (ψ y))
    {D : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] StrongDual ℝ 𝔱}
    (hD : HasStrictFDerivAt (f ∘ ψ.symm) D 0)
    (hrange : ∀ ν : StrongDual ℝ 𝔱, ν.comp ι = 0 → ∃ v, D v = ν)
    (hvan : ∀ w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      (∀ k, β k = 0 → w.1 k = 0 ∧ w.2 k = 0) → D w = 0) :
    ∃ U, x ∈ U ∧ IsConvexChart f U := by
  classical
  -- A left inverse `P` of `ι`; the covectors vanishing on the image of `ι` are those of `ker P`.
  obtain ⟨P₀, hP₀⟩ := ι.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hι)
  have hP : (LinearMap.toContinuousLinearMap P₀).comp ι = .id ℝ 𝔥 :=
    ContinuousLinearMap.coe_injective hP₀
  set R := dualRestrict (LinearMap.toContinuousLinearMap P₀).ker.subtypeL
  -- The coordinates `z_N` of nonzero weight.
  set s := Finset.univ.filter fun k ↦ β k ≠ 0
  have hs : ∀ k ∉ s, β k = 0 := fun k hk ↦ by simpa [s] using hk
  -- The slice coordinates `(π, R (f ∘ ψ⁻¹ - f x), z_N)`, where `π` projects onto the kernel of
  -- the derivative `J` of the last two.
  set J := (R.comp D).prod (finsetCoord s)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl J.ker
  set π := LinearMap.toContinuousLinearMap (Submodule.projectionOnto _ C hC)
  have hπC : π.ker = C := by
    ext v
    exact Submodule.projectionOnto_apply_eq_zero_iff hC
  have hπJ : IsCompl π.ker J.ker := hπC ▸ hC.symm
  have hΦ : HasStrictFDerivAt (fun v ↦ (π v, (R (f (ψ.symm v) - f x), finsetCoord s v)))
      (ContinuousLinearMap.equivProdOfSurjectiveOfIsCompl π J
        (LinearMap.range_eq_top.2 fun p ↦ ⟨p, Submodule.projectionOnto_apply_left hC p⟩)
        (range_prod_eq_top hP hrange fun w hw ↦ hvan w fun k hk ↦ hw k (by simp [s, hk]))
        hπJ : _ →L[ℝ] _) 0 :=
    π.hasStrictFDerivAt.prodMk ((R.hasStrictFDerivAt.comp 0 (hD.sub_const (f x))).prodMk
      (finsetCoord s).hasStrictFDerivAt)
  refine exists_isConvexChart_of_eqOn_add_weightMomentMap (ν := f x)
    (e := (ψ.trans (hΦ.toOpenPartialHomeomorph _)).trans ((Homeomorph.refl _).prodCongr
      ((kerDualHomeomorph hP).prodCongr (Homeomorph.refl _))).toOpenPartialHomeomorph)
    (disjoint_ker_dualRestrict_span hP fun k : s ↦ β k) (fun y hy ↦ ?_)
    ⟨⟨hx, by simpa [hψx] using hΦ.mem_toOpenPartialHomeomorph_source⟩, trivial⟩
    -- The last coordinates of the composite chart are `finsetCoord s ∘ ψ`, by definition.
    (show finsetCoord s (ψ x) = 0 by rw [hψx, map_zero])
  have hy' := ψ.left_inv hy.1.1
  simp only [comp_apply, OpenPartialHomeomorph.coe_trans, Homeomorph.toOpenPartialHomeomorph_apply,
    HasStrictFDerivAt.toOpenPartialHomeomorph_coe, Homeomorph.coe_prodCongr, Prod.map_snd,
    Prod.map_fst, Homeomorph.refl_apply, id_eq, hy', R, coe_kerDualHomeomorph_dualRestrict,
    hf y hy.1.1, weightMomentMap_comp_eq s hs]
  abel

end Model

/-! ### Weight charts at points with nontrivial isotropy -/

section Rotation

open Real

variable {n : ℕ} {K F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {χ : Fin n → K → Circle} {β : Fin n → StrongDual ℝ F} {exp : F → K}

/-- A vector fixed by the rotations `zⱼ ↦ χⱼ(h) zⱼ` of a family of characters `χⱼ`, with real
weights `βⱼ` in the sense that `χⱼ (exp η) = e^{i βⱼ(η)}`, has zero coordinates of nonzero
weight. -/
private theorem coord_eq_zero_of_forall_weightRotation_eq
    (hβ : ∀ k η, χ k (exp η) = Circle.exp (β k η))
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hz : ∀ h, weightRotation (fun j ↦ Complex.arg (χ j h)) z = z) {k : Fin n} (hk : β k ≠ 0) :
    z.1 k = 0 ∧ z.2 k = 0 := by
  obtain ⟨η, hη⟩ : ∃ η, β k η ≠ 0 := by
    by_contra! h
    exact hk (ContinuousLinearMap.ext h)
  -- The rotation by the angle `π / 2` in the plane `k` fixes only `0`.
  have harg : Complex.arg (χ k (exp ((π / 2 / β k η) • η))) = π / 2 := by
    rw [hβ, map_smul, smul_eq_mul, div_mul_cancel₀ _ hη]
    exact Circle.arg_exp (by linarith [pi_pos]) (by linarith [pi_pos])
  have hfix := (weightRotation_apply_eq_self_iff_apply _ z k).1
    ⟨congr($(hz (exp ((π / 2 / β k η) • η))).1 k), congr($(hz (exp ((π / 2 / β k η) • η))).2 k)⟩
  by_contra hne
  obtain ⟨m, hm⟩ := hfix (not_and_or.1 hne)
  rw [harg] at hm
  have h4 : ((4 * m - 1 : ℤ) : ℝ) * π = 0 := by push_cast; linarith
  have : 4 * m - 1 = 0 := by exact_mod_cast (mul_eq_zero.1 h4).resolve_right pi_ne_zero
  omega

end Rotation

namespace SmoothTwoForm.IsMomentMap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] {σ : SmoothTwoForm I' M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section WeightChart

variable {n : ℕ} {K F : Type*} [Monoid K] [MulAction K M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {χ : Fin n → K → Circle} {β : Fin n → StrongDual ℝ F} {exp : F → K}
  {chart : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    M (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞} {x : M}

omit [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ M] [FiniteDimensional ℝ E]
  [I.Boundaryless] [LieGroup I ∞ G] in
/-- **Orbit directions in a weight chart.** Let `K` act on `M` fixing the orbit of `x` under `G`
pointwise, for instance the stabilizer of `x` in the commutative group `G`, and let `chart` be a
chart at `x` in which `K` acts by the rotations of characters `χⱼ` with real weights `βⱼ`. Then
the tangent vectors `ξ_M(x)` to the orbit have zero coordinates of nonzero weight. -/
private theorem coord_mfderiv_fundamentalVectorField_eq_zero
    (hβ : ∀ k η, χ k (exp η) = Circle.exp (β k η)) (hx : x ∈ chart.source)
    (hequiv : ∀ h : K, ∀ y ∈ chart.source,
      chart (h • y) = weightRotation (fun j ↦ Complex.arg (χ j h)) (chart y))
    (hfix : ∀ (h : K) (g : G), h • g • x = g • x) {k : Fin n} (hk : β k ≠ 0)
    (ξ : GroupLieAlgebra I G) :
    (mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x
        (fundamentalVectorField I' ξ x)).1 k = 0 ∧
      (mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x
        (fundamentalVectorField I' ξ x)).2 k = 0 := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  -- The coordinates `(q_k, p_k)`, a continuous linear map.
  set L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × ℝ :=
    ((EuclideanSpace.proj k).comp (.fst ℝ _ _)).prod ((EuclideanSpace.proj k).comp (.snd ℝ _ _))
  -- Near `1`, the orbit `g • x` stays in the chart, where it is fixed by `K`.
  have hev : (fun g : G ↦ L (chart (g • x))) =ᶠ[𝓝 1] fun _ ↦ 0 := by
    have hc : Continuous fun g : G ↦ g • x := continuous_id.smul continuous_const
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (chart.open_source.mem_nhds (by rwa [one_smul]))] with g hg
    have h0 := coord_eq_zero_of_forall_weightRotation_eq hβ (fun h ↦ by
      rw [← hequiv h _ hg, hfix]) hk
    simp [L, h0.1, h0.2]
  have hcomp := mfderiv_comp_apply_of_eq (1 : G) (chart.mdifferentiableAt (by simp) hx)
    ((ContMDiffSMul.contMDiff_smul_const (I := I) (I' := I') (n := ∞) x).mdifferentiableAt
      (by simp)) (one_smul G x) ξ
  have hL := mfderiv_comp_apply (1 : G) L.mdifferentiableAt
    ((chart.mdifferentiableAt (by simp) ((one_smul G x).symm ▸ hx)).comp (1 : G)
      ((ContMDiffSMul.contMDiff_smul_const (I := I) (I' := I') (n := ∞) x).mdifferentiableAt
        (by simp))) ξ
  rw [show L ∘ (chart ∘ fun g : G ↦ g • x) = fun g ↦ L (chart (g • x)) from rfl, hev.mfderiv_eq,
    mfderiv_const, L.mfderiv_eq, one_smul] at hL
  rw [ContinuousLinearMap.comp_zero, hcomp] at hL
  rw [fundamentalVectorField_apply]
  exact ⟨congrArg Prod.fst hL.symm, congrArg Prod.snd hL.symm⟩

omit [I'.Boundaryless] [I.Boundaryless] in
/-- The derivative at `0` of the moment map read through the inverse of a chart, `μ ∘ chart⁻¹`,
is `dμ_x ∘ d(chart⁻¹)_0`. -/
private theorem fderiv_comp_symm_apply_apply
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hx : x ∈ chart.source)
    (hcx : chart x = 0) (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (ξ : GroupLieAlgebra I G) :
    fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm) 0
        w ξ =
      h.differential x (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) I'
        chart.symm 0 w) ξ := by
  have hs : chart.symm 0 = x := hcx ▸ chart.left_inv hx
  have h0 : (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ chart.target :=
    hcx ▸ chart.map_source hx
  have hchain := (mvfderiv_eq_fderiv_apply ((fun y ↦
    (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm) 0 w).symm.trans
    ((mvfderiv_apply_eq_mfderiv_apply _ 0 w).trans (mfderiv_comp_apply_of_eq 0
      (h.contMDiff_toContinuousLinearMap.mdifferentiableAt (by simp))
      (chart.symm.mdifferentiableAt (by simp) h0) hs w))
  exact congr($(hchain.trans (h.mfderiv_toContinuousLinearMap_apply x _)) ξ)

omit [I'.Boundaryless] [I.Boundaryless] in
/-- The derivative of `μ ∘ chart⁻¹` at `0` vanishes on the vectors whose coordinates of weight
zero vanish: these are `σ`-orthogonal to the orbit directions, which have no coordinates of
nonzero weight. -/
private theorem fderiv_comp_symm_eq_zero
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (hβ : ∀ k η, χ k (exp η) = Circle.exp (β k η)) (hx : x ∈ chart.source) (hcx : chart x = 0)
    (hequiv : ∀ h : K, ∀ y ∈ chart.source,
      chart (h • y) = weightRotation (fun j ↦ Complex.arg (χ j h)) (chart y))
    (hfix : ∀ (h : K) (g : G), h • g • x = g • x)
    (hform : ∀ v w : TangentSpace I' x,
      σ.eval₂ x v w = stdSymplecticForm (mvfderiv I' chart x v) (mvfderiv I' chart x w))
    {w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hw : ∀ k, β k = 0 → w.1 k = 0 ∧ w.2 k = 0) :
    fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm) 0
      w = 0 := by
  have hu : mvfderiv I' chart x (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      I' chart.symm 0 w) = w := by
    have hs : chart.symm 0 = x := hcx ▸ chart.left_inv hx
    have h0 : (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ chart.target :=
      hcx ▸ chart.map_source hx
    subst hs
    exact (mvfderiv_apply_eq_mfderiv_apply _ _ _).trans
      (chart.mfderiv_apply_mfderiv_symm_apply (by simp) h0 w)
  have key (ξ : GroupLieAlgebra I G) : h.differential x
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) I' chart.symm 0 w) ξ =
        0 := by
    refine ((h.differential_apply_eq_eval₂ x _ ξ).trans (hform _ _)).trans ?_
    refine (congrArg (stdSymplecticForm _) hu).trans ?_
    rw [stdSymplecticForm_apply, mvfderiv_apply_eq_mfderiv_apply,
      InfinitesimalAction.fundamental_apply]
    -- Each coordinate plane pairs to zero: either the weight or the coordinates of `w` vanish.
    have hk (k : Fin n) := coord_mfderiv_fundamentalVectorField_eq_zero (G := G) hβ hx hequiv
      hfix (k := k) (ξ := ξ)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_eq_zero fun k _ ↦ ?_, Finset.sum_eq_zero fun k _ ↦ ?_, sub_zero] <;>
      by_cases hβk : β k = 0
    all_goals first
      | simp [(hw k hβk).1, (hw k hβk).2]
      | simp [(hk k hβk).1, (hk k hβk).2]
  exact ContinuousLinearMap.ext fun ξ ↦ (fderiv_comp_symm_apply_apply h hx hcx w ξ).trans (key ξ)

omit [I'.Boundaryless] [I.Boundaryless] in
/-- The derivative of `μ ∘ chart⁻¹` at `0` is onto the covectors vanishing on the isotropy
algebra `𝔤_x`. -/
private theorem exists_fderiv_comp_symm_eq
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hx : x ∈ chart.source) (hcx : chart x = 0) {ν : StrongDual ℝ E}
    (hν : ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x, ν ξ = 0) :
    ∃ w, fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘
      chart.symm) 0 w = ν := by
  obtain ⟨u, hu⟩ : ν.toLinearMap ∈ LinearMap.range (h.differential x) :=
    (h.range_differential (hσ.isNondegenerate.nondegenerate_bilinFormAt x)).symm ▸
      (Submodule.mem_dualAnnihilator _).2 hν
  have hs := chart.mfderiv_symm_apply_mfderiv_apply (by simp) hx u
  rw [hcx] at hs
  have key (ξ : GroupLieAlgebra I G) : h.differential x
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) I' chart.symm 0
        (mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x u)) ξ =
        ν ξ :=
    (congrArg (fun v ↦ h.differential x v ξ) hs).trans congr($hu ξ)
  exact ⟨_, ContinuousLinearMap.ext fun ξ ↦
    (fderiv_comp_symm_apply_apply h hx hcx _ ξ).trans (key ξ)⟩

omit [I'.Boundaryless] [I.Boundaryless] in
/-- **Convexity charts from a weight chart of a subgroup.** Let `ι : 𝔥 → 𝔤` be injective with
image containing the isotropy algebra `𝔤_x`, and let `chart` be a symplectic chart at `x` in
which a group `K`, fixing the orbit of `x` pointwise, acts by rotations with weights `βⱼ ∈ 𝔥*`,
and in which `μ ∘ ι = μ(x) ∘ ι + μ_β`. Then `x` lies in a convexity chart of `μ`. -/
private theorem exists_isConvexChart_of_weightChart
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    {ι : F →L[ℝ] E} (hι : Injective ι)
    (hiso : ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x, ∃ η, ι η = ξ)
    (hβ : ∀ k η, χ k (exp η) = Circle.exp (β k η)) (hx : x ∈ chart.source) (hcx : chart x = 0)
    (hequiv : ∀ h : K, ∀ y ∈ chart.source,
      chart (h • y) = weightRotation (fun j ↦ Complex.arg (χ j h)) (chart y))
    (hfix : ∀ (h : K) (g : G), h • g • x = g • x)
    (hform : ∀ v w : TangentSpace I' x,
      σ.eval₂ x v w = stdSymplecticForm (mvfderiv I' chart x v) (mvfderiv I' chart x w))
    (hμ : ∀ y ∈ chart.source, ∀ η, μ y (ι η) = μ x (ι η) + weightMomentMap β (chart y) η) :
    ∃ U, x ∈ U ∧
      IsConvexChart (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) U := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ chart.target :=
    hcx ▸ chart.map_source hx
  -- `μ ∘ chart⁻¹` is smooth at `0`.
  have hcd : ContDiffAt ℝ ∞
      ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm) 0 :=
    contMDiffAt_iff_contDiffAt.1 ((h.contMDiff_toContinuousLinearMap (chart.symm 0)).comp 0
      ((chart.symm.contMDiffOn_toFun 0 h0).contMDiffAt (chart.open_target.mem_nhds h0)))
  refine exists_isConvexChart_of_comp_eq_weightMomentMap (ψ := chart.toOpenPartialHomeomorph)
    hx hcx hι (β := β) (fun y hy ↦ ?_) (hcd.hasStrictFDerivAt_fderiv (by simp))
    (fun ν hν ↦ exists_fderiv_comp_symm_eq h hσ hx hcx fun ξ hξ ↦ ?_)
    (fun w hw ↦ fderiv_comp_symm_eq_zero h hβ hx hcx hequiv hfix hform hw)
  · ext η
    exact sub_eq_iff_eq_add'.2 (hμ y hy η)
  · obtain ⟨η, rfl⟩ := hiso ξ hξ
    exact congr($hν η)

end WeightChart

/-! ### Convexity charts at every point -/

section Stabilizer

variable [CompactSpace G] [T2Space M]

omit [I'.Boundaryless] [I.Boundaryless] [CompactSpace G] [T2Space M] in
/-- An injective linear map `ι : 𝔥 → 𝔤` into the isotropy algebra `𝔤_x`, with `dim 𝔥 = dim 𝔤_x`,
is onto `𝔤_x`. -/
private theorem exists_eq_of_mem_isotropy {x : M} {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : V →ₗ[ℝ] GroupLieAlgebra I G} (hι : Injective ι)
    (hiso : ∀ η, ι η ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x)
    (hdim : Module.finrank ℝ V =
      Module.finrank ℝ ((InfinitesimalAction.fundamental I G I' M).isotropy x))
    {ξ : GroupLieAlgebra I G} (hξ : ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x) :
    ∃ η, ι η = ξ := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  have hle : LinearMap.range ι ≤
      ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule := by
    rintro _ ⟨η, rfl⟩
    exact hiso η
  rw [← LieSubalgebra.mem_toSubmodule, ← Submodule.eq_of_le_of_finrank_eq hle
    ((LinearMap.finrank_range_of_inj hι).trans hdim)] at hξ
  exact hξ

omit [I'.Boundaryless] [I.Boundaryless] [CompactSpace G] [T2Space M] in
/-- The differential at `1` of the inclusion of the stabilizer `G_x` takes values in the isotropy
algebra `𝔤_x`. -/
private theorem groupLieAlgebraMap_subtype_mem_isotropy {x : M} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F (MulAction.stabilizer G x)]
    (hφ : MDifferentiableAt 𝓘(ℝ, F) I (MulAction.stabilizer G x).subtype 1)
    (η : GroupLieAlgebra 𝓘(ℝ, F) (MulAction.stabilizer G x)) :
    (MulAction.stabilizer G x).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I η ∈
      (InfinitesimalAction.fundamental I G I' M).isotropy x := by
  rw [InfinitesimalAction.mem_isotropy_iff, InfinitesimalAction.fundamental_apply,
    MonoidHom.fundamentalVectorField_groupLieAlgebraMap _ hφ (fun _ _ ↦ rfl),
    fundamentalVectorField_apply,
    show (fun h : MulAction.stabilizer G x ↦ h • x) = fun _ ↦ x from funext fun h ↦ h.property,
    mfderiv_const]
  rfl

/-- **Convexity charts of a torus moment map.** Let a compact commutative Lie group `G` act
smoothly on a finite-dimensional symplectic manifold `(M, σ)` without boundary, preserving `σ`,
with moment map `μ`. Then every point `x` of `M`, whatever its isotropy, lies in a convexity chart
of `μ`, read in the continuous dual `𝔤*`. -/
theorem exists_isConvexChart (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) (x : M) :
    ∃ U, x ∈ U ∧
      IsConvexChart (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) U := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have hH : IsClosed (MulAction.stabilizer G x : Set G) :=
    isClosed_stabilizer (continuous_id.smul continuous_const)
  -- The stabilizer `G_x` is a compact commutative Lie group fixing `x`.
  set F := (Lie.lieSubalgebraOfSubgroup (I := I) (MulAction.stabilizer G x)).toSubmodule
  set d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hH
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have : ContMDiffSMul 𝓘(ℝ, F) I' ∞ (MulAction.stabilizer G x) M := d.contMDiffSMul
  have : CompactSpace (MulAction.stabilizer G x) := isCompact_iff_compactSpace.mp hH.isCompact
  have hφ : MDifferentiableAt 𝓘(ℝ, F) I (MulAction.stabilizer G x).subtype 1 :=
    (d.contMDiff_subtypeVal 1).mdifferentiableAt (by simp)
  obtain ⟨n, χ, β, chart, r, hβ, -, hxc, hcx, -, -, hequiv, hform, -, hμc⟩ :=
    (h.comp_monoidHom _ hφ fun _ _ ↦ rfl).exists_weightModelChart hσ (fun g ↦ hG g)
      fun g ↦ g.property
  -- The differential `dι : Lie(G_x) → 𝔤` of the inclusion is injective, onto `𝔤_x`.
  set L := (MulAction.stabilizer G x).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I
  have hL : Injective L := fun a b hab ↦ by
    rw [MonoidHom.groupLieAlgebraMap_apply, MonoidHom.groupLieAlgebraMap_apply] at hab
    exact d.injective_mfderiv_subtypeVal 1 hab
  have hiso (ξ) (hξ : ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x) :
      ∃ η, L η = ξ :=
    exists_eq_of_mem_isotropy (ι := L.toLinearMap) hL (groupLieAlgebraMap_subtype_mem_isotropy hφ)
      (Lie.finrank_lieSubalgebraOfSubgroup_stabilizer (I := I) (I' := I')
        (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G)) x) hξ
  -- `dι`, read on the model spaces.
  let ι : F →L[ℝ] E :=
    { toFun := fun η ↦ L η
      map_add' := L.map_add
      map_smul' := L.map_smul
      cont := L.continuous }
  exact h.exists_isConvexChart_of_weightChart hσ (ι := ι) hL hiso hβ hxc hcx
    (fun g y hy ↦ (hequiv g y hy).2)
    (fun g g' ↦ by rw [Subgroup.smul_def, smul_smul, mul_comm, mul_smul,
      MulAction.mem_stabilizer_iff.1 g.property])
    (hform x hxc) hμc

end Stabilizer

/-! ### Convexity of the image and connectedness of the fibres -/

section Global

variable [CompactSpace G] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **Convexity of torus moment maps.** Let a compact commutative Lie group `G` act smoothly on a
compact connected symplectic manifold `(M, σ)` without boundary, preserving `σ`, with moment map
`μ`. Then the image of `μ` is convex. -/
theorem convex_range (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    Convex ℝ (range μ) := by
  have hc := h.contMDiff_toContinuousLinearMap.continuous.isProperMap
    |>.convex_range_of_isConvexChart (h.exists_isConvexChart hσ hG)
  -- Transport back along the linear equivalence `𝔤^* ≃ 𝔤*` of algebraic and continuous duals,
  -- stated for families of functionals on the model space `E` of `𝔤`.
  have key : ∀ ν : M → Module.Dual ℝ E,
      Convex ℝ (range fun x ↦ (LinearMap.toContinuousLinearMap (ν x) : StrongDual ℝ E)) →
        Convex ℝ (range ν) := fun ν hν ↦ by
    simpa [← range_comp, Function.comp_def] using hν.linear_image
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).symm.toLinearMap
  exact key μ hc

/-- **Connectedness of the fibres of torus moment maps.** Let a compact commutative Lie group `G`
act smoothly on a compact connected symplectic manifold `(M, σ)` without boundary, preserving
`σ`, with moment map `μ`. Then every fibre of `μ` is preconnected, so connected when nonempty. -/
theorem isPreconnected_preimage_singleton
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (ν : Module.Dual ℝ (GroupLieAlgebra I G)) :
    IsPreconnected (μ ⁻¹' {ν}) := by
  have hc := h.contMDiff_toContinuousLinearMap.continuous.isProperMap
    |>.isPreconnected_preimage_singleton_of_isConvexChart (h.exists_isConvexChart hσ hG)
      (LinearMap.toContinuousLinearMap ν)
  convert hc using 1
  ext x
  exact (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).injective.eq_iff.symm

/-- **The Atiyah–Guillemin–Sternberg convexity theorem.** Let a compact connected commutative Lie
group `G`, a torus, act smoothly on a compact connected symplectic manifold `(M, σ)` without
boundary, preserving `σ`, with moment map `μ`. Then the image of `μ` is the convex hull of the
images of the fixed points, `μ(M) = conv μ(M^G)`. -/
theorem range_eq_convexHull_image_fixedPoints [PreconnectedSpace G]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    range μ = convexHull ℝ (μ '' MulAction.fixedPoints G M) := by
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact (h.range_subset_convexHull_image_fixedPoints hσ.isNondegenerate).antisymm
    (convexHull_min (image_subset_range μ _) (h.convex_range hσ hG))

end Global

end SmoothTwoForm.IsMomentMap


end TauCeti
