/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.LieChart
public import TauCeti.LinearAlgebra.Matrix.SignatureCondition
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# The tangent line of a Lie chart with the signature condition

Let `G` be a commutative group scheme over `S` with an action `ρ` of a semiring `O`, and `z` a
Lie chart of `G` over `s : Spec B ⟶ S` with matrices `m a`. Suppose the matrices satisfy the
signature condition `TauCeti.HasSignature χ m b b'` with `χ b' = 0`: some vector `X` with a unit
entry has `m a *ᵥ X = χ a • X` for all `a`, and `m b = X ξᵀ` for some `ξ`. The tangent vectors at
the unit over `B` are the points of `G` over `B[ε]` that reduce to the unit over `B`. Then the
tangent vectors with coordinates `c X ε`, for `c : B`, form a line `L`: the substitution
`ε ↦ c ε` multiplies by `c`, `O` acts on it through `χ`, and `b` maps every tangent vector into it
(`TauCeti.GroupScheme.IsLieChart.exists_tangentLine_of_hasSignature`).

Consequently, if `d` is coprime to `b` with `χ d = 0`, the kernel `K` of `ρ d` has at most a line
of tangent vectors at each point: a tangent vector `v` of `K` at `o` differs from the constant one
by a tangent vector `w` of `G` at the unit killed by `ρ d`, so `w = ρ c (ρ b w)` lies in the line,
and `v` is a substitution `ε ↦ e ε` of one fixed tangent vector `v₀`
(`TauCeti.GroupScheme.IsLieChart.exists_forall_tangent_eq_comp`).

## Main results

* `TauCeti.GroupScheme.IsLieChart.exists_tangentLine_of_hasSignature`: under the signature
  condition with `χ b' = 0`, there is an injective additive map `L` from `B` to the tangent
  vectors at the unit, compatible with the substitutions `ε ↦ c ε`, with `ρ a (L c) = L (χ a * c)`,
  such that `ρ b` maps every tangent vector into the image of `L`.
* `TauCeti.GroupScheme.IsLieChart.exists_forall_tangent_eq_comp`: for `d` coprime to `b` with
  `χ d = 0`, every tangent vector of the kernel of `ρ d` at a point `o` is obtained from one of
  them by a substitution `ε ↦ e ε`.

## Implementation notes

Adapted from `New.Variety.exists_isLieLine` and `New.Variety.IsLieLine.exists_detects_tangent` in
`src/Lib/Shimura/CongruenceRelation/KernelReduction.lean` of
leanprover-community/riemann-hypothesis, https://github.com/leanprover-community/riemann-hypothesis
at commit `bc0e48a9c6` (Apache 2.0). The source states this for the group scheme of an object of
a theta family over a field `k` over a local ring, with `b = star β - b₀` and `b' = β - b₀`; here
`G`, `O`, the base ring `B` and the elements `b`, `b'` are arbitrary. The source concludes, over
a field, that one function detects all tangent vectors of the kernel at `o`; here the conclusion
is the geometric statement before passing to functions, over any `B`, for any `K` with the
universal property of the kernel.
-/

public section

open CategoryTheory AlgebraicGeometry TrivSqZeroExt
open scoped Matrix CategoryTheory.MonObj

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] [IsCommMonObj G] {O : Type*} [Semiring O]
  {ρ : O →+* End (CommGrp.mk G)} {n : Type u} [Fintype n] [DecidableEq n] {B : CommRingCat.{u}}

omit [DecidableEq n] in
/-- If `m b = X ξᵀ`, then `ρ b` sends a tangent vector with coordinates `w ε` to one with
coordinates `⟨ξ, w⟩ X ε`. -/
private lemma IsLieChart.exists_unitCoordinates_comp_asHom_eq {s : Spec B ⟶ S}
    {U : G.left.Opens} {z : n → Γ(G.left, U)} {m : O → Matrix n n B} (h : IsLieChart G ρ s U z m)
    {X ξ : n → B} {b : O} (hm : ∀ i j, m b i j = X i * ξ j)
    {v : Over.mk (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s) ⟶ G}
    (hv : v ∈ infinitesimalPoints G
        (Spec.map (CommRingCat.ofHom (fstHom B B B : TrivSqZeroExt B B →+* B)))
        (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s)) :
    ∃ w : B, unitCoordinates z (v ≫ (ρ b).asHom.hom.hom.hom) = fun i ↦ inr (X i * w) := by
  let ε := CommRingCat.ofHom (inlHom B B)
  let π := CommRingCat.ofHom (fstHom B B B : TrivSqZeroExt B B →+* B)
  have hπ : Function.Surjective π := fst_surjective
  have hπker : RingHom.ker π.hom ^ 2 = ⊥ := by
    rw [CommRingCat.hom_ofHom]; exact kerIdeal_sq B _
  have : Surjective (Spec.map π) :=
    have := TauCeti.AlgebraicGeometry.IsFirstOrderThickening.SpecMap_of_ker_sq_eq_bot hπ hπker
    inferInstance
  have hU := h.preimage_one_eq_top ε
  refine ⟨∑ j, ξ j * (unitCoordinates z v j).snd, ?_⟩
  have hvU := preimage_left_eq_top_of_mem_infinitesimalPoints hU hv
  have h_fst (i : n) : (unitCoordinates z v i).fst = 0 := by
    simpa [π, RingHom.mem_ker] using unitCoordinates_mem_ker z hU hvU hv i
  rw [h.unitCoordinates_comp_asHom ε π hπ hπker _ hv b]
  funext i
  ext
  · simp [Matrix.mulVec, dotProduct, ε, fst_sum, h_fst]
  · simp [Matrix.mulVec, dotProduct, ε, snd_sum, h_fst, hm, Finset.mul_sum, mul_assoc]

/-- **The tangent line of a Lie chart.** Let `z` be a Lie chart over `s : Spec B ⟶ S` with
matrices `m a` satisfying the signature condition `HasSignature χ m b b'` with `χ b' = 0`. Let
`ε : B ⟶ B[ε]` and `π : B[ε] ⟶ B` be the inclusion and the projection, so that the tangent vectors
at the unit are the points over `Spec.map ε ≫ s` that are infinitesimal for `Spec.map π`. Then
there is an injective map `L` from `B` to the tangent vectors, additive (`L (c + d) = L c * L d`),
on whose image `O` acts through `χ` and the substitution `ε ↦ c ε` multiplies by `c`, and such
that `ρ b` maps every tangent vector into the image of `L`. -/
theorem IsLieChart.exists_tangentLine_of_hasSignature {s : Spec B ⟶ S} {U : G.left.Opens}
    {z : n → Γ(G.left, U)} {m : O → Matrix n n B} (h : IsLieChart G ρ s U z m) {χ : O → B}
    {b b' : O} (hχ : HasSignature χ m b b') (hb' : χ b' = 0) :
    ∃ L : B → (Over.mk (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s) ⟶ G),
      Function.Injective L ∧
      (∀ c, L c ∈ infinitesimalPoints G
        (Spec.map (CommRingCat.ofHom (fstHom B B B : TrivSqZeroExt B B →+* B)))
        (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s)) ∧
      (∀ c d, L (c + d) = L c * L d) ∧
      (∀ a c, L c ≫ (ρ a).asHom.hom.hom.hom = L (χ a * c)) ∧
      (∀ c d (q : Over.mk (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s) ⟶
          Over.mk (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s)),
        q.left = Spec.map (CommRingCat.ofHom
          (TrivSqZeroExt.map (c • LinearMap.id : B →ₗ[B] B) : TrivSqZeroExt B B →+* _)) →
        q ≫ L d = L (c * d)) ∧
      ∀ v ∈ infinitesimalPoints G
        (Spec.map (CommRingCat.ofHom (fstHom B B B : TrivSqZeroExt B B →+* B)))
        (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s),
        ∃ c, v ≫ (ρ b).asHom.hom.hom.hom = L c := by
  obtain ⟨X, ξ, ⟨l, hl⟩, hX, hm⟩ := hasSignature_iff.mp hχ
  set ε := CommRingCat.ofHom (inlHom B B)
  set π := CommRingCat.ofHom (fstHom B B B : TrivSqZeroExt B B →+* B)
  have hπ : Function.Surjective π := fst_surjective
  have hπker : RingHom.ker π.hom ^ 2 = ⊥ := by
    rw [CommRingCat.hom_ofHom]; exact kerIdeal_sq B _
  have : Surjective (Spec.map π) :=
    have := TauCeti.AlgebraicGeometry.IsFirstOrderThickening.SpecMap_of_ker_sq_eq_bot hπ hπker
    inferInstance
  have hU := h.preimage_one_eq_top ε
  -- `L c` is the tangent vector with coordinates `c X ε`.
  have h_exu (c : B) := existsUnique_mem_infinitesimalPoints_unitCoordinates_eq
    h.isEtaleCoordinates hπ hπker hU (fun i ↦ inr (X i * c)) fun i ↦ by simp [π, RingHom.mem_ker]
  choose L hL using fun c ↦ (h_exu c).exists
  refine ⟨L, fun c d hcd ↦ ?_, fun c ↦ (hL c).1, fun c d ↦ ?_, fun a c ↦ ?_,
    fun c d q hq ↦ ?_, fun v hv ↦ ?_⟩
  · -- the `l`-th coordinate is `X l c ε`, and `X l` is a unit
    have h_l := congrFun (congrArg (unitCoordinates z) hcd) l
    rw [(hL c).2, (hL d).2] at h_l
    simpa [hl.mul_right_inj] using congrArg snd h_l
  · refine (h_exu (c + d)).unique (hL (c + d)) ⟨mul_mem (hL c).1 (hL d).1, ?_⟩
    rw [h.unitCoordinates_mul ε π hπ hπker _ (hL c).1 _ (hL d).1, (hL c).2, (hL d).2]
    funext i
    simp [mul_add]
  · refine (h_exu (χ a * c)).unique ⟨infinitesimalPoints_le_comap _ (hL c).1, ?_⟩ (hL (χ a * c))
    rw [h.unitCoordinates_comp_asHom ε π hπ hπker _ (hL c).1 a, (hL c).2]
    funext i
    have hXi := congrFun (hX a) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hXi
    ext
    · simp [Matrix.mulVec, dotProduct, ε, fst_sum]
    · simp only [Matrix.mulVec, dotProduct, ε, snd_sum]
      simp [← mul_assoc, ← Finset.sum_mul, hXi]
      ring
  · -- the substitution `ε ↦ c ε` multiplies the coordinates by `c`
    refine (h_exu (c * d)).unique ⟨comp_mem_infinitesimalPoints (k := 𝟙 _) (hL d).1 _ ?_, ?_⟩
      (hL (c * d))
    · rw [hq, Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      ext; simp
    · rw [unitCoordinates_comp z hU (preimage_left_eq_top_of_mem_infinitesimalPoints hU (hL d).1)
        q hq, (hL d).2]
      funext i
      simp [mul_left_comm c]
  · -- `ρ b` sends `v` to the tangent vector with coordinates `⟨ξ, w⟩ X ε`
    obtain ⟨w, hw⟩ := h.exists_unitCoordinates_comp_asHom_eq (fun i j ↦ by
      simpa [hb', Matrix.vecMulVec_apply] using congrFun (congrFun hm i) j) hv
    exact ⟨w, (h_exu w).unique ⟨infinitesimalPoints_le_comap _ hv, hw⟩ (hL w)⟩

/-- **Kernels have at most a line of tangent vectors.** Let `z` be a Lie chart over
`s : Spec B ⟶ S` with matrices satisfying `HasSignature χ m b b'` with `χ b' = 0`, and let `d` be
coprime to `b` (`r * d + c * b = 1`) with `χ d = 0`. Let `j : K ⟶ G` be a monomorphism killed by
`ρ d` through which every point killed by `ρ d` factors, for instance the kernel of `ρ d`. Then at
each point `o` of `K` over `s` there is a tangent vector `v₀` of `K` over `Spec B[ε]` such that
every tangent vector `v` at `o` is obtained from `v₀` by a substitution `ε ↦ e ε`. -/
theorem IsLieChart.exists_forall_tangent_eq_comp {s : Spec B ⟶ S} {U : G.left.Opens}
    {z : n → Γ(G.left, U)} {m : O → Matrix n n B} (h : IsLieChart G ρ s U z m) {χ : O → B}
    {b b' : O} (hχ : HasSignature χ m b b') (hb' : χ b' = 0) {d c r : O} (hd : χ d = 0)
    (hrc : r * d + c * b = 1) {K : Over S} (j : K ⟶ G) [Mono j]
    (hj : j ≫ (ρ d).asHom.hom.hom.hom = 1)
    (h_lift : ∀ ⦃T : Over S⦄ (w : T ⟶ G), w ≫ (ρ d).asHom.hom.hom.hom = 1 → ∃ u, u ≫ j = w)
    (o : Over.mk s ⟶ K) :
    ∃ v₀ : Over.mk (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s) ⟶ K,
      ∀ v : Over.mk (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s) ⟶ K,
        Spec.map (CommRingCat.ofHom (fstHom B B B : TrivSqZeroExt B B →+* B)) ≫ v.left =
          o.left →
        ∃ e : B, ∀ q : Over.mk (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s) ⟶
            Over.mk (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s),
          q.left = Spec.map (CommRingCat.ofHom
            (TrivSqZeroExt.map (e • LinearMap.id : B →ₗ[B] B) : TrivSqZeroExt B B →+* _)) →
          v = q ≫ v₀ := by
  set ε := CommRingCat.ofHom (inlHom B B)
  set π := CommRingCat.ofHom (fstHom B B B : TrivSqZeroExt B B →+* B)
  obtain ⟨L, -, -, hL_add, hL_act, hL_scale, hL_im⟩ :=
    h.exists_tangentLine_of_hasSignature hχ hb'
  have hπε : Spec.map π ≫ Spec.map ε = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
  -- `p` is the constant tangent vector at `o`, and `v₀` lifts its translate by `L 1`.
  let p : Over.mk (Spec.map ε ≫ s) ⟶ G :=
    Over.homMk (U := Over.mk (Spec.map ε ≫ s)) (V := Over.mk s) (Spec.map ε) ≫ o ≫ j
  have hp : p ≫ (ρ d).asHom.hom.hom.hom = 1 := by
    simp only [p, Category.assoc, hj, MonObj.comp_one]
  have hL0 : L 0 = 1 := by
    simpa using (hL_add 0 0).symm
  obtain ⟨v₀, hv₀⟩ := h_lift (L 1 * p) (by
    rw [MonObj.mul_comp, hL_act, hd, zero_mul, hL0, hp, mul_one])
  refine ⟨v₀, fun v hv ↦ ?_⟩
  -- `w = v / p` is a tangent vector killed by `ρ d`, so it is `ρ c (ρ b w)`, in the line.
  have hw_mem : v ≫ j / p ∈ infinitesimalPoints G (Spec.map π) (Spec.map ε ≫ s) := by
    rw [div_mem_infinitesimalPoints_iff]
    ext : 1
    simp only [Over.comp_left, Over.homMk_left, p]
    simp only [reassoc_of% hv, reassoc_of% hπε]
  have hw_d : (v ≫ j / p) ≫ (ρ d).asHom.hom.hom.hom = 1 := by
    rw [GrpObj.div_comp, Category.assoc, hj, hp, div_one, MonObj.comp_one]
  obtain ⟨e', he'⟩ := hL_im _ hw_mem
  have hw : v ≫ j / p = L (χ c * e') := by
    have h1 : v ≫ j / p = (v ≫ j / p) ≫ (ρ (r * d + c * b)).asHom.hom.hom.hom := by
      rw [hrc, map_one, End.one_asHom]
      simp
    simp only [map_add, map_mul, End.add_asHom, End.mul_asHom, CommGrp.add_hom_hom_hom,
      MonObj.comp_mul, CommGrp.comp_hom, Grp.comp', Mon.comp_hom'] at h1
    rw [h1, reassoc_of% hw_d, reassoc_of% he', MonObj.one_comp, one_mul, hL_act]
  refine ⟨χ c * e', fun q hq ↦ (cancel_mono j).mp ?_⟩
  have hqp : q ≫ p = p := by
    have hq_ε : q ≫ Over.homMk (U := Over.mk (Spec.map ε ≫ s)) (V := Over.mk s) (Spec.map ε) =
        Over.homMk (Spec.map ε) := by
      ext : 1
      simp only [Over.comp_left, Over.homMk_left, hq, ← Spec.map_comp]
      congr 1
      ext x
      · rw [CommRingCat.comp_apply]
        simp [ε]
      · rw [CommRingCat.comp_apply]
        simp [ε]
    simp only [p, ← Category.assoc, hq_ε]
  rw [Category.assoc, hv₀, MonObj.comp_mul, hL_scale _ _ q hq, hqp, mul_one, ← hw,
    div_mul_cancel]

end TauCeti.GroupScheme
