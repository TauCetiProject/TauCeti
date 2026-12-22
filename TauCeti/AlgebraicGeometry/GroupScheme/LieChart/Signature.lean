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
`ε ↦ c ε` (`TauCeti.GroupScheme.dualNumberScale`) multiplies by `c`, `O` acts on it through `χ`,
and `b` maps every tangent vector into it. This is the predicate
`TauCeti.GroupScheme.IsTangentLine`, and the line exists by
`TauCeti.GroupScheme.IsLieChart.exists_isTangentLine_of_hasSignature`.

Consequently, if `d` is coprime to `b` with `χ d = 0`, the kernel `K` of `ρ d` has at most a line
of tangent vectors at each point: a tangent vector `v` of `K` at `o` differs from the constant one
by a tangent vector `w` of `G` at the unit killed by `ρ d`, so `w = ρ c (ρ b w)` lies in the line,
and `v` is a substitution `ε ↦ e ε` of one fixed tangent vector `v₀`
(`TauCeti.GroupScheme.IsTangentLine.exists_forall_tangent_eq_comp`). This uses only the tangent
line, not the chart.

## Main results

* `TauCeti.GroupScheme.IsTangentLine`: an injective homomorphism `L` from `B` to the tangent
  vectors at the unit, compatible with the substitutions `ε ↦ c ε`, with `ρ a (L c) = L (χ a * c)`,
  such that `ρ b` maps every tangent vector into the image of `L`.
* `TauCeti.GroupScheme.IsLieChart.exists_isTangentLine_of_hasSignature`: under the signature
  condition with `χ b' = 0`, a Lie chart has such a tangent line.
* `TauCeti.GroupScheme.IsTangentLine.exists_forall_tangent_eq_comp`: for `d` coprime to `b` with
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

/-- The substitution `ε ↦ c ε` of `B[ε]` fixes `B`. -/
@[reassoc]
private lemma specMap_map_smul_comp_specMap_inlHom (c : B) :
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map (c • LinearMap.id : B →ₗ[B] B) :
        TrivSqZeroExt B B →+* TrivSqZeroExt B B)) ≫
      Spec.map (CommRingCat.ofHom (inlHom B B)) = Spec.map (CommRingCat.ofHom (inlHom B B)) := by
  rw [← Spec.map_comp]
  congr 1
  ext x : 2
  ext <;> simp

/-- The substitution `ε ↦ c ε` of `B[ε]`, as an endomorphism of `Spec B[ε]` over `S` through
`s : Spec B ⟶ S`. -/
noncomputable def dualNumberScale (s : Spec B ⟶ S) (c : B) :
    Over.mk (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s) :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (TrivSqZeroExt.map (c • LinearMap.id : B →ₗ[B] B) : TrivSqZeroExt B B →+* TrivSqZeroExt B B)))
    (specMap_map_smul_comp_specMap_inlHom_assoc c s)

/-- The underlying morphism of `dualNumberScale s c` is the spectrum of `ε ↦ c ε`. -/
@[simp]
theorem dualNumberScale_left (s : Spec B ⟶ S) (c : B) :
    (dualNumberScale s c).left = Spec.map (CommRingCat.ofHom
      (TrivSqZeroExt.map (c • LinearMap.id : B →ₗ[B] B) :
        TrivSqZeroExt B B →+* TrivSqZeroExt B B)) := by
  simp [dualNumberScale]

variable (ρ) in
/-- **Tangent lines.** Let `s : Spec B ⟶ S`. The tangent vectors at the unit over `B` are the
points of `G` over `B[ε]` that reduce to the unit over `B`. A homomorphism `L` from `B` to them is
a *tangent line* on which `O` acts through `χ : O → B` and into which `ρ b` maps all tangent
vectors if `L` is injective, compatible with the substitutions `ε ↦ c ε`, satisfies
`ρ a (L c) = L (χ a * c)`, and `ρ b` maps every tangent vector into the image of `L`. -/
structure IsTangentLine (s : Spec B ⟶ S) (χ : O → B) (b : O)
    (L : Multiplicative B →* infinitesimalPoints G
      (Spec.map (CommRingCat.ofHom (fstHom B B B : TrivSqZeroExt B B →+* B)))
      (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s)) : Prop where
  /-- `L` is injective. -/
  injective : Function.Injective L
  /-- `O` acts on the image of `L` through `χ`. -/
  comp_asHom (a : O) (c : B) :
    (L (.ofAdd c)).val ≫ (ρ a).asHom.hom.hom.hom = (L (.ofAdd (χ a * c))).val
  /-- The substitution `ε ↦ c ε` multiplies `L` by `c`. -/
  dualNumberScale_comp (c d : B) :
    dualNumberScale s c ≫ (L (.ofAdd d)).val = (L (.ofAdd (c * d))).val
  /-- `ρ b` maps every tangent vector into the image of `L`. -/
  exists_comp_asHom_eq : ∀ v ∈ infinitesimalPoints G
      (Spec.map (CommRingCat.ofHom (fstHom B B B : TrivSqZeroExt B B →+* B)))
      (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s),
    ∃ c, v ≫ (ρ b).asHom.hom.hom.hom = (L (.ofAdd c)).val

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
  have hU := h.preimage_one_eq_top ε
  refine ⟨∑ j, ξ j * (unitCoordinates z v j).snd, ?_⟩
  have hvU := preimage_left_eq_top_of_mem_infinitesimalPoints hU hv
  have h_fst (i : n) : (unitCoordinates z v i).fst = 0 := by
    simpa [RingHom.mem_ker] using unitCoordinates_mem_ker z hU hvU hv i
  rw [h.unitCoordinates_comp_asHom ε _ fst_surjective (kerIdeal_sq B B) _ hv b]
  funext i
  ext
  · simp [Matrix.mulVec, dotProduct, ε, fst_sum, h_fst]
  · simp [Matrix.mulVec, dotProduct, ε, snd_sum, h_fst, hm, Finset.mul_sum, mul_assoc]

/-- **The tangent line of a Lie chart.** Let `z` be a Lie chart over `s : Spec B ⟶ S` with
matrices `m a` satisfying the signature condition `HasSignature χ m b b'` with `χ b' = 0`. Then
there is a tangent line `L` on which `O` acts through `χ` and into which `ρ b` maps all tangent
vectors: `L c` is the tangent vector with coordinates `c X ε`, for the eigenvector `X` of the
signature condition. -/
theorem IsLieChart.exists_isTangentLine_of_hasSignature {s : Spec B ⟶ S} {U : G.left.Opens}
    {z : n → Γ(G.left, U)} {m : O → Matrix n n B} (h : IsLieChart G ρ s U z m) {χ : O → B}
    {b b' : O} (hχ : HasSignature χ m b b') (hb' : χ b' = 0) :
    ∃ L, IsTangentLine ρ s χ b L := by
  obtain ⟨X, ξ, ⟨l, hl⟩, hX, hm⟩ := hasSignature_iff.mp hχ
  set ε := CommRingCat.ofHom (inlHom B B)
  set π := CommRingCat.ofHom (fstHom B B B : TrivSqZeroExt B B →+* B)
  have hπ : Function.Surjective π := fst_surjective
  have hπker : RingHom.ker π.hom ^ 2 = ⊥ := kerIdeal_sq B B
  have hU := h.preimage_one_eq_top ε
  -- `L c` is the tangent vector with coordinates `c X ε`.
  have h_exu (c : B) := existsUnique_mem_infinitesimalPoints_unitCoordinates_eq
    h.isEtaleCoordinates hπ hπker hU (fun i ↦ inr (X i * c)) fun i ↦ by simp [π, RingHom.mem_ker]
  choose L hL using fun c ↦ (h_exu c).exists
  have hL_add (c d : B) : L (c + d) = L c * L d := by
    refine (h_exu (c + d)).unique (hL (c + d)) ⟨mul_mem (hL c).1 (hL d).1, ?_⟩
    rw [h.unitCoordinates_mul ε π hπ hπker _ (hL c).1 _ (hL d).1, (hL c).2, (hL d).2]
    funext i
    simp [mul_add]
  refine ⟨MonoidHom.mk' (fun c ↦ ⟨L c.toAdd, (hL _).1⟩) fun c d ↦ Subtype.ext (hL_add _ _),
    fun c d hcd ↦ ?_, fun a c ↦ ?_, fun c d ↦ ?_, fun v hv ↦ ?_⟩ <;>
    simp only [MonoidHom.mk'_apply, toAdd_ofAdd] at *
  · -- the `l`-th coordinate is `X l c ε`, and `X l` is a unit
    have h_l := congrFun (congrArg (unitCoordinates z ∘ Subtype.val) hcd) l
    simp only [Function.comp_apply, (hL _).2] at h_l
    simpa [hl.mul_right_inj] using congrArg snd h_l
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
    · rw [dualNumberScale_left, Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      ext; simp
    · rw [unitCoordinates_comp z hU (preimage_left_eq_top_of_mem_infinitesimalPoints hU (hL d).1)
        _ (dualNumberScale_left s c), (hL d).2]
      funext i
      simp [mul_left_comm c]
  · -- `ρ b` sends `v` to the tangent vector with coordinates `⟨ξ, w⟩ X ε`
    obtain ⟨w, hw⟩ := h.exists_unitCoordinates_comp_asHom_eq (fun i j ↦ by
      simpa [hb', Matrix.vecMulVec_apply] using congrFun (congrFun hm i) j) hv
    exact ⟨w, (h_exu w).unique ⟨infinitesimalPoints_le_comap _ hv, hw⟩ (hL w)⟩

/-- On points, `f + g` acts as the product of `f` and `g`. -/
private lemma comp_asHom_add {T : Over S} (v : T ⟶ G) (f g : End (CommGrp.mk G)) :
    v ≫ (f + g).asHom.hom.hom.hom = v ≫ f.asHom.hom.hom.hom * v ≫ g.asHom.hom.hom.hom := by
  rw [End.add_asHom, CommGrp.add_hom_hom_hom, MonObj.comp_mul]

/-- On points, `f * g` acts as `g` followed by `f`. -/
private lemma comp_asHom_mul {T : Over S} (v : T ⟶ G) (f g : End (CommGrp.mk G)) :
    v ≫ (f * g).asHom.hom.hom.hom = (v ≫ g.asHom.hom.hom.hom) ≫ f.asHom.hom.hom.hom := by
  simp [End.mul_asHom]

/-- On points, `1` acts as the identity. -/
private lemma comp_asHom_one {T : Over S} (v : T ⟶ G) :
    v ≫ (1 : End (CommGrp.mk G)).asHom.hom.hom.hom = v := by
  rw [End.one_asHom]
  exact Category.comp_id v

/-- **Kernels have at most a line of tangent vectors.** Let `L` be a tangent line over
`s : Spec B ⟶ S` on which `O` acts through `χ` and into which `ρ b` maps all tangent vectors, and
let `d` be coprime to `b` (`r * d + c * b = 1`) with `χ d = 0`. Let `j : K ⟶ G` be a monomorphism
killed by `ρ d` through which every point killed by `ρ d` factors, for instance the kernel of
`ρ d`. Then at each point `o` of `K` over `s` there is a tangent vector `v₀` of `K` over
`Spec B[ε]` such that every tangent vector `v` at `o` is obtained from `v₀` by a substitution
`ε ↦ e ε`. -/
theorem IsTangentLine.exists_forall_tangent_eq_comp {s : Spec B ⟶ S} {χ : O → B} {b : O} {L}
    (hL : IsTangentLine ρ s χ b L) {d c r : O} (hd : χ d = 0) (hrc : r * d + c * b = 1)
    {K : Over S} (j : K ⟶ G) [Mono j] (hj : j ≫ (ρ d).asHom.hom.hom.hom = 1)
    (h_lift : ∀ ⦃T : Over S⦄ (w : T ⟶ G), w ≫ (ρ d).asHom.hom.hom.hom = 1 → ∃ u, u ≫ j = w)
    (o : Over.mk s ⟶ K) :
    ∃ v₀ : Over.mk (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s) ⟶ K,
      ∀ v : Over.mk (Spec.map (CommRingCat.ofHom (inlHom B B)) ≫ s) ⟶ K,
        Spec.map (CommRingCat.ofHom (fstHom B B B : TrivSqZeroExt B B →+* B)) ≫ v.left =
          o.left →
        ∃ e : B, v = dualNumberScale s e ≫ v₀ := by
  let ε := CommRingCat.ofHom (inlHom B B)
  let π := CommRingCat.ofHom (fstHom B B B : TrivSqZeroExt B B →+* B)
  have hπε : Spec.map π ≫ Spec.map ε = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    -- `π` is a retraction of `ε`: `fst (inl x) = x`
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (fst_inl B)))
  -- `p` is the constant tangent vector at `o`, and `v₀` lifts its translate by `L 1`.
  let p : Over.mk (Spec.map ε ≫ s) ⟶ G :=
    Over.homMk (U := Over.mk (Spec.map ε ≫ s)) (V := Over.mk s) (Spec.map ε) ≫ o ≫ j
  have hp : p ≫ (ρ d).asHom.hom.hom.hom = 1 := by
    simp only [p, Category.assoc, hj, MonObj.comp_one]
  obtain ⟨v₀, hv₀⟩ := h_lift ((L (.ofAdd 1)).val * p) (by
    rw [MonObj.mul_comp, hL.comp_asHom, hd, zero_mul, ofAdd_zero, map_one, OneMemClass.coe_one,
      hp, mul_one])
  refine ⟨v₀, fun v (hv : Spec.map π ≫ v.left = o.left) ↦ ?_⟩
  -- `w = v / p` is a tangent vector killed by `ρ d`, so it is `ρ c (ρ b w)`, in the line.
  have hw_mem : v ≫ j / p ∈ infinitesimalPoints G (Spec.map π) (Spec.map ε ≫ s) := by
    rw [div_mem_infinitesimalPoints_iff]
    ext : 1
    simp only [Over.comp_left, Over.homMk_left, p]
    simp only [reassoc_of% hv, reassoc_of% hπε]
  have hw_d : (v ≫ j / p) ≫ (ρ d).asHom.hom.hom.hom = 1 := by
    rw [GrpObj.div_comp, Category.assoc, hj, hp, div_one, MonObj.comp_one]
  obtain ⟨e', he'⟩ := hL.exists_comp_asHom_eq _ hw_mem
  have hw : v ≫ j / p = (L (.ofAdd (χ c * e'))).val :=
    calc v ≫ j / p = (v ≫ j / p) ≫ (ρ (r * d + c * b)).asHom.hom.hom.hom := by
          rw [hrc, map_one, comp_asHom_one]
      _ = (L (.ofAdd (χ c * e'))).val := by
          rw [map_add, map_mul, map_mul, comp_asHom_add, comp_asHom_mul, comp_asHom_mul, hw_d,
            MonObj.one_comp, one_mul, he', hL.comp_asHom]
  refine ⟨χ c * e', (cancel_mono j).mp ?_⟩
  have hqp : dualNumberScale s (χ c * e') ≫ p = p := by
    have hq_ε : dualNumberScale s (χ c * e') ≫
        Over.homMk (U := Over.mk (Spec.map ε ≫ s)) (V := Over.mk s) (Spec.map ε) =
          Over.homMk (Spec.map ε) := by
      ext : 1
      simp only [Over.comp_left, Over.homMk_left, dualNumberScale_left]
      exact specMap_map_smul_comp_specMap_inlHom _
    simp only [p, ← Category.assoc, hq_ε]
  rw [Category.assoc, hv₀, MonObj.comp_mul, hL.dualNumberScale_comp, hqp, mul_one, ← hw,
    div_mul_cancel]

end TauCeti.GroupScheme
