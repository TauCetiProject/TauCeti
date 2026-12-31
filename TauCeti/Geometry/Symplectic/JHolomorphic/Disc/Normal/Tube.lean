/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.FiberStructure
public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Normal.Bundle
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.Differential
import TauCeti.Topology.VectorBundle.Radius

/-!
# The tube of pseudoholomorphic normal discs around a curve

Let `C` be a compact embedded pseudoholomorphic curve in an almost complex four-manifold `(X, J)`.
Taubes works in a tubular neighbourhood of `C` that is foliated by pseudoholomorphic discs normal
to `C`: it is the image of a disc bundle of the normal bundle `N_C` under a map `Ψ` that is the
identity on `C`, has the inclusion of the normal directions as its derivative along `C`, and maps
the discs in the fibres of `N_C` to pseudoholomorphic discs. This file constructs `Ψ`.

The construction starts from a map `e : E → X` from the total space of a complex vector bundle on a
compact manifold `B`, whose derivative along the fibres at the zero vectors is a complex linear
isomorphism onto the tangent spaces of `X`. It plays the role of the exponential map on `TX|_C`.
Reading `J` in the fibres of `E` through `e` (`TauCeti.fiberStructure`), the normal disc map
(`TauCeti.normalDiscMap`) gives the discs in the fibres of `E`, and the **normal tube map**
(`TauCeti.normalTubeMap`) of an isometric embedding `ν : L → E` of a complex line bundle is the
composite

`Ψ(ξ) = e(normalDiscMap (ν ξ))`.

On a disc bundle of `L` of small radius `Ψ` is `C^n`, if the data on `E` are of class `C^(n+3)` and
those on `L` of class `C^n`, its restriction to the complex line of every
unit vector is a pseudoholomorphic disc, and its derivative along the fibres at the zero vectors is
that of `e ∘ ν` (`TauCeti.exists_pos_contMDiffOn_normalTubeMap`). If moreover the zero section is
embedded in `X`, transversely to the directions in `L`, and `dim X = dim B + 2`, then on a smaller
disc bundle `Ψ` is an injective `C^n` local diffeomorphism, hence a diffeomorphism onto an open
neighbourhood of the image of `B`, and the discs are embedded and pairwise disjoint
(`TauCeti.exists_pos_isLocalDiffeomorphOn_normalTubeMap`). The exponential map of a Riemannian
metric on `X` provides such a map `e`
(`TauCeti.exists_pos_isLocalDiffeomorphOn_normalTubeMap_riemannianExp`).

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Appendix E.
-/

public noncomputable section

open Bundle Complex Metric Set Function Filter
open scoped Topology Manifold ContDiff

namespace TauCeti

universe u v

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ EB H} {B : Type*}
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]

variable {F : Type u} {E : B → Type v} [∀ b, NormedAddCommGroup (E b)]
  [∀ b, NormedSpace ℂ (E b)] [∀ b, FiniteDimensional ℂ (E b)]
  {L : B → Type*} [IsManifold IX ∞ X]

/-- The **normal tube map** `Ψ(ξ) = e(normalDiscMap (ν ξ))`: it sends a vector `ξ ∈ L_b` to the
point of `X` obtained by applying the normal disc map, for the almost complex structure `J` read in
the fibres of `E` through `e : E → X`, to `ν ξ ∈ E_b`, and then `e`. Here `t` is the rescaling
factor and `c` the normalization of the normal disc map. -/
def normalTubeMap (J : SmoothAlmostComplexStructure IX X) (e : TotalSpace F E → X)
    (ν : ∀ b, L b → E b) (t c : ℝ) (v : TotalSpace ℂ L) : X :=
  e (normalDiscMap (fiberStructure J e) t c ⟨v.proj, ν v.proj v.snd⟩)

/-- The normal tube map on a vector given by its base point and fibre component. -/
theorem normalTubeMap_mk (J : SmoothAlmostComplexStructure IX X) (e : TotalSpace F E → X)
    (ν : ∀ b, L b → E b) (t c : ℝ) (b : B) (v : L b) :
    normalTubeMap J e ν t c ⟨b, v⟩ = e (normalDiscMap (fiberStructure J e) t c ⟨b, ν b v⟩) :=
  (rfl)

/-- On the zero section the normal tube map is `e`. -/
@[simp]
theorem normalTubeMap_mk_zero [∀ b, Zero (L b)] (J : SmoothAlmostComplexStructure IX X)
    (e : TotalSpace F E → X) {ν : ∀ b, L b → E b} (t c : ℝ) {b : B} (hν : ν b 0 = 0) :
    normalTubeMap J e ν t c ⟨b, 0⟩ = e ⟨b, 0⟩ := by
  rw [normalTubeMap_mk, hν, normalDiscMap_mk_zero]

variable [∀ b, NormedAddCommGroup (L b)] [∀ b, NormedSpace ℂ (L b)]

/-- If the normal disc map is given on complex lines by discs with the prescribed first jets, then
the fibre derivative of the normal tube map at a zero vector is that of `e ∘ ν`. -/
private theorem fiberDeriv_normalTubeMap_apply {J : SmoothAlmostComplexStructure IX X}
    {e : TotalSpace F E → X} {b : B} {ν : ∀ b, L b →ₗᵢ[ℂ] E b} {t c : ℝ}
    (he : MDifferentiableAt 𝓘(ℝ, E b) IX (fun y : E b ↦ e ⟨b, y⟩) 0)
    (hΨ : MDifferentiableAt 𝓘(ℝ, L b) IX
      (fun y : L b ↦ normalTubeMap J e (fun b ↦ ν b) t c ⟨b, y⟩) 0)
    (hdisc : ∀ s : E b, ‖s‖ = 1 → ∃ u : ℂ → E b, u 0 = 0 ∧ DifferentiableAt ℝ u 0 ∧
      fderiv ℝ u 0 1 = s ∧ ∀ a : ℂ, normalDiscMap (fiberStructure J e) t c ⟨b, a • s⟩ =
        (⟨b, u a⟩ : TotalSpace F E))
    (v : L b) :
    fiberDeriv IX (normalTubeMap J e (fun b ↦ ν b) t c) b 0 v = fiberDeriv IX e b 0 (ν b v) := by
  -- The two sides live in the tangent spaces at `Ψ ⟨b, 0⟩` and at `e ⟨b, 0⟩`. These points are
  -- only propositionally equal, but every tangent space of `X` is definitionally the model space
  -- `EX`, so the statement, and each link of the chain closing the proof, is an equality in `EX`.
  obtain rfl | hv := eq_or_ne v 0
  -- both sides are zero
  · simp only [map_zero]
    rfl
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  obtain ⟨u, hu0, hud, hu1, hu⟩ := hdisc (ν b (‖v‖⁻¹ • v)) (by
    rw [(ν b).norm_map, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv'])
  let ℓ : ℂ →L[ℝ] L b := (ContinuousLinearMap.toSpanSingleton ℂ (‖v‖⁻¹ • v)).restrictScalars ℝ
  have hℓ : ℓ (‖v‖ : ℂ) = v := by
    simp [ℓ, Complex.coe_smul, smul_smul, hv']
  -- along the complex line of `v` both maps are the disc `e ∘ u`
  have hcomp : (fun y : L b ↦ normalTubeMap J e (fun b ↦ ν b) t c ⟨b, y⟩) ∘ ℓ =
      (fun y : E b ↦ e ⟨b, y⟩) ∘ u := by
    funext a
    have h : ν b (ℓ a) = a • ν b (‖v‖⁻¹ • v) := (ν b).map_smul a _
    simp only [comp_apply, normalTubeMap_mk, h, hu a]
  have huv : fderiv ℝ u 0 (‖v‖ : ℂ) = ν b v := by
    have h : (‖v‖ : ℂ) = ‖v‖ • (1 : ℂ) := by simp
    rw [h, map_smul, hu1, ← Complex.coe_smul, ← (ν b).map_smul, Complex.coe_smul, smul_smul,
      mul_inv_cancel₀ hv', one_smul]
  have h1 := mfderiv_comp_apply_of_eq (0 : ℂ) hΨ ℓ.differentiableAt.mdifferentiableAt
    (map_zero ℓ) (‖v‖ : ℂ)
  have h2 := mfderiv_comp_apply_of_eq (0 : ℂ) he hud.mdifferentiableAt hu0 (‖v‖ : ℂ)
  rw [ℓ.hasFDerivAt.hasMFDerivAt.mfderiv, hΨ.hasMFDerivAt_fiberDeriv.mfderiv] at h1
  rw [hud.hasFDerivAt.hasMFDerivAt.mfderiv, he.hasMFDerivAt_fiberDeriv.mfderiv] at h2
  -- a chain of equalities in `EX` through the tangent spaces at `Ψ ⟨b, 0⟩`, `(Ψ ∘ ℓ) 0`,
  -- `(e ∘ u) 0` and `e ⟨b, 0⟩`: these base points are only propositionally equal, but all these
  -- tangent spaces are definitionally `EX`, which `mfderiv_congr (E' := EX)` makes explicit
  exact (congrArg (fiberDeriv IX (normalTubeMap J e (fun b ↦ ν b) t c) b 0) hℓ.symm).trans
    (h1.symm.trans ((DFunLike.congr_fun (mfderiv_congr (E' := EX) hcomp) (‖v‖ : ℂ)).trans
      (h2.trans (congrArg (fiberDeriv IX e b 0) huv))))

/-- If the normal disc map is given on the complex line of `ν s` by a `C¹` disc `u` solving the
Cauchy--Riemann equation on the disc of radius `R`, then `a ↦ Ψ(a s)` is pseudoholomorphic at each
point `z` of that disc at which `e` has an invertible fibre derivative. -/
private theorem isPseudoholomorphicAt_normalTubeMap_smul {J : SmoothAlmostComplexStructure IX X}
    {e : TotalSpace F E → X} {b : B} {ν : ∀ b, L b →ₗᵢ[ℂ] E b} {t c R : ℝ} {s : L b} {z : ℂ}
    {u : ℂ → E b}
    (hdisc : ∀ a : ℂ, normalDiscMap (fiberStructure J e) t c (⟨b, a • ν b s⟩ : TotalSpace F E) =
      ⟨b, u a⟩)
    (hu : ContDiffOn ℝ 1 u (ball 0 R))
    (hCR : ∀ z ∈ ball (0 : ℂ) R,
      fderiv ℝ u z 1 + fiberStructure J e b (u z) (fderiv ℝ u z Complex.I) = 0)
    (hz : z ∈ ball (0 : ℂ) R)
    (hinv : (fiberDeriv IX e
      (normalDiscMap (fiberStructure J e) t c (⟨b, ν b (z • s)⟩ : TotalSpace F E)).proj
      (normalDiscMap (fiberStructure J e) t c ⟨b, ν b (z • s)⟩).snd).IsInvertible) :
    IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J
      (fun a : ℂ ↦ normalTubeMap J e (fun b ↦ ν b) t c ⟨b, a • s⟩) z := by
  have hdisc' (a : ℂ) : normalDiscMap (fiberStructure J e) t c
      (⟨b, ν b (a • s)⟩ : TotalSpace F E) = ⟨b, u a⟩ := by
    rw [map_smul, hdisc a]
  -- `hinv` is now about the fibre derivative at `(⟨b, u z⟩ : TotalSpace F E).snd`, that is `u z`
  rw [hdisc' z] at hinv
  simp only [normalTubeMap_mk, hdisc']
  exact isPseudoholomorphicAt_comp_totalSpaceMk_comp
    ((hu.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
    (hCR z hz) hinv

variable [TopologicalSpace B] [ChartedSpace H B] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [TopologicalSpace (TotalSpace ℂ L)]
  [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] [VectorBundle ℝ ℂ L]

omit [∀ b, FiniteDimensional ℂ (E b)] [VectorBundle ℂ ℂ L] in
/-- Let `e` be `C^n`, `n ≠ 0`, with invertible fibre derivatives at the zero vectors, and let
`Φ : L → E` be a map which is continuous at the zero vectors and sends each to the zero vector over
the same point. Then on a disc bundle of `L` of positive radius `Φ` takes values where `e` is `C^n`
with invertible fibre derivative. -/
private theorem exists_pos_forall_contMDiffAt_and_isInvertible {n : ℕ} (hn : n ≠ 0)
    [VectorBundle ℝ F E] [CompleteSpace F] [CompactSpace B] [ContinuousFiberNorm ℂ L]
    [IsManifold I n B] [ContMDiffVectorBundle n F E I] {e : TotalSpace F E → X}
    {Φ : TotalSpace ℂ L → TotalSpace F E}
    (he : ∀ b, ContMDiffAt (I.prod 𝓘(ℝ, F)) IX n e ⟨b, 0⟩)
    (hinv : ∀ b, (fiberDeriv IX e b 0).IsInvertible)
    (hΦ : ∀ b, ContinuousAt Φ (zeroSection ℂ L b)) (hΦ0 : ∀ b, Φ (zeroSection ℂ L b) = ⟨b, 0⟩) :
    ∃ r > 0, ∀ b, ∀ v : L b, ‖v‖ ≤ r → ContMDiffAt (I.prod 𝓘(ℝ, F)) IX n e (Φ ⟨b, v⟩) ∧
      (fiberDeriv IX e (Φ ⟨b, v⟩).proj (Φ ⟨b, v⟩).snd).IsInvertible := by
  have h1n : (1 : ℕ∞ω) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have : IsManifold I 1 B := .of_le h1n
  have : ContMDiffVectorBundle 1 F E I := .of_le h1n
  have hgood (b : B) : ∀ᶠ v in 𝓝 (zeroSection ℂ L b), ContMDiffAt (I.prod 𝓘(ℝ, F)) IX n e (Φ v) ∧
      (fiberDeriv IX e (Φ v).proj (Φ v).snd).IsInvertible := by
    have h := (hΦ b).tendsto
    rw [hΦ0 b] at h
    exact h.eventually (((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (he b)).and
      (((he b).of_le h1n).eventually_isInvertible_fiberDeriv (hinv b)))
  obtain ⟨r, hr, hU⟩ :=
    isCompact_univ.exists_pos_forall_norm_le_subset_bundle_of_continuousFiberNorm
      isOpen_interior fun b _ ↦ mem_interior_iff_mem_nhds.2 (hgood b)
  exact ⟨r, hr, fun b v hv ↦ interior_subset (hU b (mem_univ b) v hv)⟩

omit [IsManifold IX ∞ X] [∀ b, NormedSpace ℂ (L b)] [VectorBundle ℂ ℂ L] [VectorBundle ℝ ℂ L] in
/-- A map which is `C^k`, `k ≠ 0`, on a disc bundle of positive radius is differentiable at the zero
vectors. -/
private theorem mdifferentiableAt_zeroSection_of_contMDiffOn [ContinuousFiberNorm ℂ L]
    {g : TotalSpace ℂ L → X} {k : ℕ∞ω} (hk : k ≠ 0) {r : ℝ} (hr : 0 < r)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℂ)) IX k g {v | ‖v.snd‖ < r}) (b : B) :
    MDifferentiableAt (I.prod 𝓘(ℝ, ℂ)) IX g (zeroSection ℂ L b) :=
  (hg.contMDiffAt ((isOpen_lt ContinuousFiberNorm.continuous_norm continuous_const).mem_nhds
    ((norm_zero (E := L b)).trans_lt hr))).mdifferentiableAt hk

/-- **The family of pseudoholomorphic normal discs in an almost complex manifold.** Let `B` be a
compact manifold without boundary, `E → B` a complex vector bundle of class `C^(n+3)`, `n ≠ 0`, with
continuous fibre norm, and `e` a map from the total space of `E` to an almost complex manifold
`(X, J)` which is `C^(n+3)` at the zero vectors and whose derivatives along the fibres there are
complex linear isomorphisms. Let `ν : L → E` be a fibrewise isometric `C^n` embedding of a complex
line bundle whose squared fibre norm is `C^n`. Then for a suitable normalization `c`, rescaling
factor `t` and radius `R`, the normal tube map `Ψ` has the following properties.

* `Ψ` is `C^n` on the disc bundle of radius `R` of `L`.
* For every unit vector `s` of `L_b`, the map `a ↦ Ψ(a s)` is pseudoholomorphic on the disc of
  radius `R` in `ℂ`.
* The derivative of `Ψ` along the fibre at the zero vector of `L_b` is the composite of `ν` and the
  derivative of `e` along the fibre.

It agrees with `e` on the zero section (`TauCeti.normalTubeMap_mk_zero`). -/
theorem exists_pos_contMDiffOn_normalTubeMap {n : ℕ} (hn : n ≠ 0)
    [VectorBundle ℝ F E] [VectorBundle ℂ F E]
    [I.Boundaryless] [FiniteDimensional ℝ EB]
    [CompactSpace B] [ContinuousFiberNorm F E] [IsManifold I (n + 3) B]
    [ContMDiffVectorBundle (n + 3) F E I] [ContMDiffVectorBundle n ℂ L I]
    (J : SmoothAlmostComplexStructure IX X) {e : TotalSpace F E → X}
    (he : ∀ b, ContMDiffAt (I.prod 𝓘(ℝ, F)) IX (n + 3) e ⟨b, 0⟩)
    (hinv : ∀ b, (fiberDeriv IX e b 0).IsInvertible)
    (hI : ∀ b (v : E b), fiberDeriv IX e b 0 (Complex.I • v) =
      J (e ⟨b, 0⟩) (fiberDeriv IX e b 0 v))
    (ν : ∀ b, L b →ₗᵢ[ℂ] E b)
    (hν : ContMDiff (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, F)) n
      (fun v : TotalSpace ℂ L ↦ (⟨v.proj, ν v.proj v.snd⟩ : TotalSpace F E)))
    (hL : ContMDiff (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) n (fun v : TotalSpace ℂ L ↦ ‖v.snd‖ ^ 2)) :
    ∃ c > 0, ∃ t > 0, ∃ R > 0,
      ContMDiffOn (I.prod 𝓘(ℝ, ℂ)) IX n (normalTubeMap J e (fun b ↦ ν b) t c)
        {v : TotalSpace ℂ L | ‖v.snd‖ < R} ∧
      (∀ b, ∀ s : L b, ‖s‖ = 1 → ∀ z ∈ ball (0 : ℂ) R,
        IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J
          (fun a : ℂ ↦ normalTubeMap J e (fun b ↦ ν b) t c ⟨b, a • s⟩) z) ∧
      ∀ b (v : L b), fiberDeriv IX (normalTubeMap J e (fun b ↦ ν b) t c) b 0 v =
        fiberDeriv IX e b 0 (ν b v) := by
  have h1n : (1 : ℕ∞ω) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have h2 : (n + 2 : ℕ∞ω) + 1 ≤ n + 3 := by rw [add_assoc]; norm_num
  have : IsManifold I (n + 2) B := .of_le (n := (n + 3 : ℕ∞ω)) (le_self_add.trans h2)
  have : IsManifold I n B := .of_le (n := (n + 3 : ℕ∞ω)) le_self_add
  have : IsManifold I 1 B := .of_le h1n
  have : ContMDiffVectorBundle (n + 2) F E I :=
    .of_le (n := (n + 3 : ℕ∞ω)) (le_self_add.trans h2)
  have : ContMDiffVectorBundle n F E I := .of_le (n := (n + 3 : ℕ∞ω)) le_self_add
  have : ContMDiffVectorBundle 1 F E I := .of_le h1n
  -- over an empty base there is nothing to prove; otherwise `F` is isomorphic to a fibre
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b₀⟩⟩
  · exact ⟨1, one_pos, 1, one_pos, 1, one_pos, fun v _ ↦ isEmptyElim v.proj, fun b ↦ isEmptyElim b,
      fun b ↦ isEmptyElim b⟩
  have : FiniteDimensional ℂ F := LinearEquiv.finiteDimensional
    ((trivializationAt F E b₀).continuousLinearEquivAt ℂ b₀
      (mem_baseSet_trivializationAt F E b₀)).toLinearEquiv
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have he1 (b : B) : ContMDiffAt (I.prod 𝓘(ℝ, F)) IX 1 e ⟨b, 0⟩ :=
    (he b).of_le (h1n.trans le_self_add)
  -- the family of normal discs in the fibres of `E`
  obtain ⟨c, hc, t, ht, R₀, hR₀, hdisc, hΦ⟩ := exists_pos_contMDiffAt_normalDiscMap hn
    (J := fiberStructure J e) (K := univ) isCompact_univ
    (fun b _ ↦ contMDiffAt_fiberStructure h2 (by simp) (he b) (hinv b))
    (.of_forall fun b v ↦ (fiberStructure_apply_eq_iff (hinv b)).2 (hI b v))
    (fun b _ ↦ ((he1 b).eventually_isInvertible_fiberDeriv (hinv b)).mono fun v hv ↦
      fiberStructure_apply_apply hv) ν (fun v _ ↦ hν v) (fun v _ ↦ hL v)
  set Φ : TotalSpace ℂ L → TotalSpace F E := fun v ↦
    normalDiscMap (fiberStructure J e) t c ⟨v.proj, ν v.proj v.snd⟩
  have : ContinuousFiberNorm ℂ L := ⟨by simpa [Real.sqrt_sq] using hL.continuous.sqrt⟩
  -- near the zero section, its values lie where `e` is `C^n` with invertible fibre derivative
  obtain ⟨r, hr, hU⟩ := exists_pos_forall_contMDiffAt_and_isInvertible hn (Φ := Φ)
    (fun b ↦ (he b).of_le le_self_add) hinv
    (fun b ↦ (hΦ _ (mem_univ _) ((norm_zero (E := L b)).trans_lt hR₀)).continuousAt)
    (fun b ↦ by simp [Φ, zeroSection])
  have hΨ : ContMDiffOn (I.prod 𝓘(ℝ, ℂ)) IX n (normalTubeMap J e (fun b ↦ ν b) t c)
      {v : TotalSpace ℂ L | ‖v.snd‖ < min R₀ r} := fun v hv ↦
    ((hU v.proj v.snd (hv.le.trans (min_le_right _ _))).1.comp v
      (hΦ v (mem_univ _) (hv.trans_le (min_le_left _ _)))).contMDiffWithinAt
  refine ⟨c, hc, t, ht, min R₀ r, lt_min hR₀ hr, hΨ, fun b s hs z hz ↦ ?_, fun b v ↦ ?_⟩
  · obtain ⟨hdisc, hsmooth, -, hCR⟩ := hdisc b (mem_univ b) (ν b s) (by rw [(ν b).norm_map, hs])
    have hz' : ‖z • s‖ < min R₀ r := by simpa [norm_smul, hs] using hz
    -- the invertibility in `hU` is stated at `Φ ⟨b, z • s⟩`, which unfolds to the normal disc map
    exact isPseudoholomorphicAt_normalTubeMap_smul hdisc hsmooth hCR
      (ball_subset_ball (min_le_left _ _) hz) (hU b (z • s) (hz'.le.trans (min_le_right _ _))).2
  · refine fiberDeriv_normalTubeMap_apply ((he1 b).mdifferentiableAt one_ne_zero).comp_totalSpaceMk
      ((mdifferentiableAt_zeroSection_of_contMDiffOn (mod_cast hn) (lt_min hR₀ hr) hΨ
        b).comp_totalSpaceMk (F := ℂ) (I := I)) (fun s hs ↦ ?_) v
    obtain ⟨hdisc, hsmooth, hjet, -⟩ := hdisc b (mem_univ b) s hs
    exact ⟨_, by simp, (hsmooth.contDiffAt (isOpen_ball.mem_nhds
      (mem_ball_self hR₀))).differentiableAt one_ne_zero, hjet, hdisc⟩

/-- **The tube of pseudoholomorphic normal discs.** In the situation of
`TauCeti.exists_pos_contMDiffOn_normalTubeMap`, let `f(b) = e(0_b)` be an injective immersion of
`B` into a Hausdorff manifold `X` with `dim X = dim B + 2`, such that no nonzero vector of `L` is
mapped to a tangent vector of `f` by the derivative of `e ∘ ν` along the fibre. Then `c`, `t` and
`R` can be chosen such that, moreover, the normal tube map is injective and a `C^n` local
diffeomorphism on the disc bundle of radius `R` of `L`. It is thus a `C^n` diffeomorphism from this
disc bundle onto an open neighbourhood of `f(B)`, which is foliated by the embedded
pseudoholomorphic discs `a ↦ Ψ(a s)`. -/
theorem exists_pos_isLocalDiffeomorphOn_normalTubeMap {n : ℕ} (hn : n ≠ 0)
    [VectorBundle ℝ F E] [VectorBundle ℂ F E]
    [I.Boundaryless] [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space X]
    [ContinuousFiberNorm F E] [IsManifold I (n + 3) B]
    [ContMDiffVectorBundle (n + 3) F E I] [ContMDiffVectorBundle n ℂ L I]
    (J : SmoothAlmostComplexStructure IX X) {e : TotalSpace F E → X}
    (he : ∀ b, ContMDiffAt (I.prod 𝓘(ℝ, F)) IX (n + 3) e ⟨b, 0⟩)
    (hinv : ∀ b, (fiberDeriv IX e b 0).IsInvertible)
    (hI : ∀ b (v : E b), fiberDeriv IX e b 0 (Complex.I • v) =
      J (e ⟨b, 0⟩) (fiberDeriv IX e b 0 v))
    (ν : ∀ b, L b →ₗᵢ[ℂ] E b)
    (hν : ContMDiff (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, F)) n
      (fun v : TotalSpace ℂ L ↦ (⟨v.proj, ν v.proj v.snd⟩ : TotalSpace F E)))
    (hL : ContMDiff (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) n (fun v : TotalSpace ℂ L ↦ ‖v.snd‖ ^ 2))
    (hinj : Injective fun b ↦ e ⟨b, 0⟩)
    (himm : ∀ b, Injective (mfderiv I IX (fun b ↦ e ⟨b, 0⟩) b))
    (htrans : ∀ b (u : TangentSpace I b) (v : L b),
      mfderiv I IX (fun b ↦ e ⟨b, 0⟩) b u = fiberDeriv IX e b 0 (ν b v) → v = 0)
    (hdim : Module.finrank ℝ EX = Module.finrank ℝ EB + 2) :
    ∃ c > 0, ∃ t > 0, ∃ R > 0,
      InjOn (normalTubeMap J e (fun b ↦ ν b) t c) {v : TotalSpace ℂ L | ‖v.snd‖ < R} ∧
      IsLocalDiffeomorphOn (I.prod 𝓘(ℝ, ℂ)) IX n (normalTubeMap J e (fun b ↦ ν b) t c)
        {v : TotalSpace ℂ L | ‖v.snd‖ < R} ∧
      (∀ b, ∀ s : L b, ‖s‖ = 1 → ∀ z ∈ ball (0 : ℂ) R,
        IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J
          (fun a : ℂ ↦ normalTubeMap J e (fun b ↦ ν b) t c ⟨b, a • s⟩) z) ∧
      ∀ b (v : L b), fiberDeriv IX (normalTubeMap J e (fun b ↦ ν b) t c) b 0 v =
        fiberDeriv IX e b 0 (ν b v) := by
  obtain ⟨c, hc, t, ht, R, hR, hΨ, hhol, hjet⟩ :=
    exists_pos_contMDiffOn_normalTubeMap hn J he hinv hI ν hν hL
  have : FiniteDimensional ℝ EX := Module.finite_of_finrank_pos (by lia)
  have h1n : (1 : ℕ∞ω) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hn0 : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  have : IsManifold I n B := .of_le (n := (n + 3 : ℕ∞ω)) le_self_add
  have : IsManifold I 1 B := .of_le h1n
  have : ContMDiffVectorBundle 1 ℂ L I := .of_le h1n
  have : ContinuousFiberNorm ℂ L := ⟨by simpa [Real.sqrt_sq] using hL.continuous.sqrt⟩
  have hopen : IsOpen {v : TotalSpace ℂ L | ‖v.snd‖ < R} :=
    isOpen_lt ContinuousFiberNorm.continuous_norm continuous_const
  have h0 (b : B) : normalTubeMap J e (fun b ↦ ν b) t c ⟨b, 0⟩ = e ⟨b, 0⟩ :=
    normalTubeMap_mk_zero J e t c (map_zero (ν b))
  -- at the zero vectors the differential is injective, by transversality
  have hloc (b : B) : IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, ℂ)) IX n
      (normalTubeMap J e (fun b ↦ ν b) t c) (zeroSection ℂ L b) := by
    have hmem : zeroSection ℂ L b ∈ {v : TotalSpace ℂ L | ‖v.snd‖ < R} :=
      (norm_zero (E := L b)).trans_lt hR
    have hΨb := mdifferentiableAt_zeroSection_of_contMDiffOn hn0 hR hΨ b
    refine isLocalDiffeomorphAt_of_injective_mfderiv hΨ hopen hmem
      BoundarylessManifold.isInteriorPoint h1n
      (hΨb.injective_mfderiv_zeroSection_of_fiberDeriv fun u v huv ↦ ?_)
      (by simp [hdim, Module.finrank_prod])
    -- the summands lie in the tangent spaces at `Ψ ⟨b, 0⟩` and at `e ⟨b, 0⟩`, which are only
    -- propositionally the same point, so they are added in the model space `EX`
    have huv' : (mfderiv I IX (fun b ↦ e ⟨b, 0⟩) b u + fiberDeriv IX e b 0 (ν b v) : EX) = 0 :=
      (congrArg₂ (fun x y : EX ↦ x + y)
        (DFunLike.congr_fun (mfderiv_congr (E := EB) (E' := EX) (funext h0)) u)
        (hjet b v)).symm.trans huv
    have hv : v = 0 := neg_eq_zero.1 (htrans b u (-v) (by
      rw [map_neg, map_neg]
      exact eq_neg_of_add_eq_zero_left huv'))
    subst hv
    rw [map_zero, map_zero] at huv'
    exact ⟨(injective_iff_map_eq_zero _).1 (himm b) u ((add_zero _).symm.trans huv'), rfl⟩
  obtain ⟨U, hUo, hKU, hUinj, hUloc⟩ := InjOn.exists_isOpen_superset_isLocalDiffeomorphOn
    (f := normalTubeMap J e (fun b ↦ ν b) t c) (K := range (zeroSection ℂ L))
    (by
      rintro _ ⟨b, rfl⟩ _ ⟨b', rfl⟩ h
      exact congrArg (zeroSection ℂ L) (hinj (((h0 b).symm.trans h).trans (h0 b'))))
    (isCompact_range (Trivialization.continuous_zeroSection ℝ)) (forall_mem_range.2 hloc)
  obtain ⟨r, hr, hrU⟩ :=
    isCompact_univ.exists_pos_forall_norm_le_subset_bundle_of_continuousFiberNorm hUo
      fun b _ ↦ hKU (mem_range_self b)
  have hsub : {v : TotalSpace ℂ L | ‖v.snd‖ < min R r} ⊆ U := fun v hv ↦
    hrU v.proj (mem_univ _) v.snd (hv.le.trans (min_le_right _ _))
  exact ⟨c, hc, t, ht, min R r, lt_min hR hr, hUinj.mono hsub, fun v ↦ hUloc ⟨v, hsub v.property⟩,
    fun b s hs z hz ↦ hhol b s hs z (ball_subset_ball (min_le_left _ _) hz), hjet⟩

section Exponential

variable [RiemannianBundle (fun x : X ↦ TangentSpace IX x)] {f : B → X}
  {A : ∀ b, E b ≃L[ℝ] TangentSpace IX (f b)}

/-- **The tube of pseudoholomorphic normal discs, in metric exponential coordinates.** Let
`f : B → X` be an injective immersion of a compact manifold without boundary into a Hausdorff almost
complex manifold `(X, J)` without boundary, with a smooth Riemannian metric, with
`dim X = dim B + 2`. Let `E` be the bundle
`f^* TX`, presented as a complex vector bundle on `B` with isomorphisms `A b : E_b → T_{f b} X`
which are complex linear for `J` and jointly `C^(n+3)`, `n ≠ 0`, and let `ν : L → E` be a fibrewise
isometric `C^n` embedding of a complex line bundle, with `C^n` squared fibre norm, that is
transverse to `B`.
For a compact embedded pseudoholomorphic curve in an almost complex four-manifold, `L` is its
normal bundle.

Then for suitable `c`, `t` and `R` the normal tube map `Ψ` of
`e(v) = exp_{f b}(A b v)`, for `v ∈ E_b`, has the following properties.

* It extends `f`: `Ψ(0_b) = f b`, and its derivative along the fibre `L_b` at `0_b` is `A b ∘ ν b`,
  the inclusion of the normal directions.
* It is injective and a `C^n` local diffeomorphism on the disc bundle of radius `R` of `L`.
* For every unit vector `s` of `L`, the map `a ↦ Ψ(a s)` is pseudoholomorphic on the disc of radius
  `R`. -/
theorem exists_pos_isLocalDiffeomorphOn_normalTubeMap_riemannianExp {n : ℕ} (hn : n ≠ 0)
    [VectorBundle ℝ F E] [VectorBundle ℂ F E] [I.Boundaryless] [IX.Boundaryless]
    [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EX] [CompactSpace B] [T2Space X]
    [ContinuousFiberNorm F E] [IsManifold I (n + 3) B]
    [ContMDiffVectorBundle (n + 3) F E I] [ContMDiffVectorBundle n ℂ L I]
    [IsContMDiffRiemannianBundle IX ∞ EX (fun x : X ↦ TangentSpace IX x)]
    (J : SmoothAlmostComplexStructure IX X)
    (hA : ContMDiff (I.prod 𝓘(ℝ, F)) IX.tangent (n + 3)
      (fun v : TotalSpace F E ↦ (⟨f v.proj, A v.proj v.snd⟩ : TangentBundle IX X)))
    (hAI : ∀ b (v : E b), A b (Complex.I • v) = J (f b) (A b v))
    (ν : ∀ b, L b →ₗᵢ[ℂ] E b)
    (hν : ContMDiff (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, F)) n
      (fun v : TotalSpace ℂ L ↦ (⟨v.proj, ν v.proj v.snd⟩ : TotalSpace F E)))
    (hL : ContMDiff (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) n (fun v : TotalSpace ℂ L ↦ ‖v.snd‖ ^ 2))
    (hinj : Injective f) (himm : ∀ b, Injective (mfderiv I IX f b))
    (htrans : ∀ b (u : TangentSpace I b) (v : L b), mfderiv I IX f b u = A b (ν b v) → v = 0)
    (hdim : Module.finrank ℝ EX = Module.finrank ℝ EB + 2) :
    ∃ c > 0, ∃ t > 0, ∃ R > 0, ∃ Ψ : TotalSpace ℂ L → X,
      Ψ = normalTubeMap J (fun v : TotalSpace F E ↦
        Manifold.riemannianExp IX X (f v.proj) (A v.proj v.snd)) (fun b ↦ ν b) t c ∧
      (∀ b, Ψ ⟨b, 0⟩ = f b) ∧
      (∀ b (v : L b), fiberDeriv IX Ψ b 0 v = (A b (ν b v) : EX)) ∧
      InjOn Ψ {v : TotalSpace ℂ L | ‖v.snd‖ < R} ∧
      IsLocalDiffeomorphOn (I.prod 𝓘(ℝ, ℂ)) IX n Ψ {v : TotalSpace ℂ L | ‖v.snd‖ < R} ∧
      ∀ b, ∀ s : L b, ‖s‖ = 1 → ∀ z ∈ ball (0 : ℂ) R,
        IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) J
          (fun a : ℂ ↦ Ψ ⟨b, a • s⟩) z := by
  set e : TotalSpace F E → X := fun v ↦ Manifold.riemannianExp IX X (f v.proj) (A v.proj v.snd)
  have he0 (b : B) : e ⟨b, 0⟩ = f b := by simp [e]
  have hD (b : B) (v : E b) : fiberDeriv IX e b 0 v = (A b v : EX) :=
    Bundle.fiberDeriv_riemannianExp_fiberwise_zero (F := F) (K := IX) (N := X) (b := f)
      (fun b ↦ (A b : E b →L[ℝ] TangentSpace IX (f b))) b v
  have hbase (b : B) : (mfderiv I IX (fun b ↦ e ⟨b, 0⟩) b : EB →L[ℝ] EX) = mfderiv I IX f b :=
    mfderiv_congr (E' := EX) (funext he0)
  have he (b : B) : ContMDiffAt (I.prod 𝓘(ℝ, F)) IX (n + 3) e ⟨b, 0⟩ := by
    refine ContMDiffAt.comp (⟨b, 0⟩ : TotalSpace F E) (I' := IX.tangent)
      (g := fun z : TangentBundle IX X ↦ Manifold.riemannianExp IX X z.proj z.snd) ?_
      hA.contMDiffAt
    have hmem : (⟨f b, A b 0⟩ : TangentBundle IX X) ∈
        {z : TangentBundle IX X | z.snd ∈ Manifold.expDomain IX X z.proj} := by
      rw [map_zero]
      exact Manifold.zero_mem_expDomain (f b)
    exact (Manifold.contMDiffOn_riemannianExp_tangentBundle.contMDiffAt
      (Manifold.isOpen_setOfPred_mem_expDomain.mem_nhds hmem)).of_le (by simp)
  -- `e ⟨b, 0⟩ = f b` holds only propositionally (`he0`), but the tangent spaces of `X` at both
  -- points are definitionally the model space `EX`. So `hD` and `hbase` are stated in `EX`, and
  -- they transport the hypotheses on `A b` and on `f` to the fibre derivative of `e` and to the
  -- zero section `b ↦ e ⟨b, 0⟩`. In particular `A b`, an equivalence onto `T_{f b} X`, witnesses
  -- the invertibility of the fibre derivative of `e`, a map into `T_{e ⟨b, 0⟩} X`.
  have hinv (b : B) : (fiberDeriv IX e b 0).IsInvertible :=
    ⟨A b, ContinuousLinearMap.ext fun v ↦ (hD b v).symm⟩
  obtain ⟨c, hc, t, ht, R, hR, hinjΨ, hloc, hhol, hjet⟩ :=
    exists_pos_isLocalDiffeomorphOn_normalTubeMap hn J he hinv
      (fun b v ↦ (hD b _).trans ((hAI b v).trans ((J.apply_congr (he0 b).symm _).trans
        (congrArg (J (e ⟨b, 0⟩)) (hD b v).symm)))) ν hν hL
      (fun b b' h ↦ hinj ((he0 b).symm.trans (h.trans (he0 b'))))
      (fun b ↦ by rw [hbase]; exact himm b)
      (fun b u v h ↦ htrans b u v
        ((DFunLike.congr_fun (hbase b) u).symm.trans (h.trans (hD b _)))) hdim
  exact ⟨c, hc, t, ht, R, hR, _, rfl, fun b ↦ (normalTubeMap_mk_zero (ν := fun b ↦ ν b) J e t c
      (map_zero (ν b))).trans (he0 b),
    fun b v ↦ (hjet b v).trans (hD b _), hinjΨ, hloc, hhol⟩

end Exponential

end TauCeti
