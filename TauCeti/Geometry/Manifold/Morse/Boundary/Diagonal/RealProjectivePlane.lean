/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Cohomology
public import TauCeti.Geometry.Manifold.Morse.Stable.RealProjectivePlane
public import TauCeti.Geometry.Manifold.Projectivization.Map
import TauCeti.Algebra.Category.ModuleCat.Topology.Homology
import TauCeti.Algebra.Homology.ModuleCat.Bilinear
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph

/-!
# The mod-two Morse cup product of the real projective plane

The mod-two cohomology ring of the real projective plane is `𝔽₂[x] / (x³)`, with `x` of degree
one: the square of the generator of `H¹(ℝℙ²; 𝔽₂)` is the generator of `H²(ℝℙ²; 𝔽₂)`. This file
computes this square with the mod-two Morse cup product
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCohomologyCupProduct`), which counts
Y-shaped flow lines `W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)` of three Morse–Smale pseudo-gradients.

**The Morse data.** Let `f` be the moment function `[v] ↦ (∑ i, w i * v i ^ 2) / ∑ i, v i ^ 2` on
`ℝℙ² = ℙ ℝ (Fin 3 → ℝ)`, with increasing weights `w 0 < w 1 < w 2`, so that `[e₀]`, `[e₁]` and
`[e₂]` are its minimum, saddle and maximum, and `X` an adapted pseudo-gradient commuting with the
sign changes of the homogeneous coordinates
(`TauCeti.exists_isAdaptedPseudoGradient_projectiveMomentFunction_mfderiv_smul`). Three such
data with the same critical points never form a Morse–Smale triple: a common critical point `y`
is its own Y-slice, transverse only if `ind₀ y ≥ ind₁ y + ind₂ y`, and summed over the three
critical points this reads `3 ≥ 6`. So the root is `(f, X)`, and the two leaves are its pullbacks
along the projective shears `σₐ` (`TauCeti.shearDiffeomorph`), induced by the linear maps
`v ↦ (v 0 + a v 1, v 1 + a v 2, v 2)` (`TauCeti.shearFinThree`), for `a = 1` and `a = -1`: the
functions `f ∘ σₐ` with the pseudo-gradients `σₐ^* X`.

**The stable and unstable manifolds.** By
`TauCeti.IsAdaptedPseudoGradient.stableSet_mk_single_projectiveMomentFunction_real` and its
unstable counterpart, the stable manifold of the minimum of `X` is the affine open `v 0 ≠ 0` and
its unstable manifold of the maximum is the affine open `v 2 ≠ 0`. Pulling back, a point `[v]`
flowing under `σₐ^* X` to the saddle or the maximum of `f ∘ σₐ` lies on the line `v 0 + a v 1 = 0`,
and a point coming under `X` from the saddle or the minimum of `f` lies on the line `v 2 = 0`.

**Transversality.** These three lines are not concurrent, and the critical points of the three
data avoid the lines of the other two except where they are forced to meet them. The two lines of
the leaves meet at the maximum `[e₂]` of the root, in the open unstable manifold of the root; there
their stable manifolds are the two lines, whose tangent lines in the affine chart at `[e₂]` are
`z 0 + a z 1 = 0`, transverse for `a = ±1`. The line of the root meets the line of the leaf
`σₐ^* X` only at the saddle of `f ∘ σₐ`; there the unstable manifold of the root and the unstable
manifold of that saddle lie on the same line, so the stable and unstable manifolds of the saddle,
transverse at their critical point, give the transversality. Hence the three pseudo-gradients form
a Morse–Smale triple
(`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleTriple_mpullback_shearDiffeomorph`).

**The square.** The only Y-flow line from the maximum `[e₂]` of `f` to the saddles of the leaves
is the constant one at `[e₂]`, the intersection of the two lines
(`TauCeti.IsAdaptedPseudoGradient.morseYSlice_mpullback_shearDiffeomorph`). A nonzero cocycle
of degree one takes the value `1` at the only saddle, and the mod-two Morse boundary of `f`
vanishes, so no coboundary of degree two is nonzero at `[e₂]`. Hence the cup product of nonzero
classes of degree one is nonzero
(`IsMorseSmaleTriple.morseCohomologyCupProduct_ne_zero_shearDiffeomorph`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`): this is `x² ≠ 0`. The cube `x³` lies in degree `3`, above the
dimension, where every cup product vanishes
(`IsMorseSmaleTriple.morseCohomologyCupProduct_eq_zero_of_finrank_lt`, in the same namespace).

## Main declarations

* `TauCeti.shearFinThree`: the shear `v ↦ (v 0 + a v 1, v 1 + a v 2, v 2)` of `ℝ³`.
* `TauCeti.shearDiffeomorph`: the projective shear of `ℝℙ²` it induces.
* `TauCeti.IsAdaptedPseudoGradient.isMorseSmale_projectiveMomentFunction_comp_real`: every
  pseudo-gradient adapted to the moment function composed with a diffeomorphism is Morse–Smale.
* `TauCeti.IsAdaptedPseudoGradient.isMorseSmaleTriple_mpullback_shearDiffeomorph`: the
  root `X` and its pullbacks along the shears for `a = 1` and `a = -1` form a Morse–Smale triple.
* `TauCeti.IsAdaptedPseudoGradient.morseYSlice_mpullback_shearDiffeomorph`: the
  Y-slice from the maximum to the two saddles is the maximum.
* `IsMorseSmaleTriple.morseCohomologyCupProduct_ne_zero_shearDiffeomorph`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`: the cup product of nonzero classes of degree one is nonzero.

## References

* K. Fukaya, *Morse homotopy, A∞-category, and Floer homologies*, Proceedings of GARC Workshop on
  Geometry and Topology '93, Lecture Notes Ser. 18, Seoul Nat. Univ., 1993, 1–102 (the Morse cup
  product by counting Y-shaped flow lines of three Morse functions).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Theorem 3.12 (the cohomology
  ring `H*(ℝℙⁿ; ℤ/2) = ℤ/2[x] / (x^{n+1})`).
-/

public section

open Function Set Filter Projectivization Module
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace TauCeti

/-! ### Shears of `ℝ³` -/

/-- **The shear** `v ↦ (v 0 + a v 1, v 1 + a v 2, v 2)` of `ℝ³`, a linear automorphism with inverse
`u ↦ (u 0 - a u 1 + a² u 2, u 1 - a u 2, u 2)`. It induces a projective transformation of `ℝℙ²`
fixing `[e₀]` and preserving the line `v 2 = 0`. -/
noncomputable def shearFinThree (a : ℝ) : (Fin 3 → ℝ) ≃ₗ[ℝ] Fin 3 → ℝ where
  toFun v := ![v 0 + a * v 1, v 1 + a * v 2, v 2]
  invFun u := ![u 0 - a * u 1 + a ^ 2 * u 2, u 1 - a * u 2, u 2]
  map_add' v v' := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp [mul_add, mul_left_comm]
  left_inv v := by
    ext i
    fin_cases i <;> simp; ring
  right_inv u := by
    ext i
    fin_cases i <;> simp; ring

@[simp]
theorem shearFinThree_apply (a : ℝ) (v : Fin 3 → ℝ) :
    shearFinThree a v = ![v 0 + a * v 1, v 1 + a * v 2, v 2] :=
  (rfl)

@[simp]
theorem shearFinThree_symm_apply (a : ℝ) (u : Fin 3 → ℝ) :
    (shearFinThree a).symm u = ![u 0 - a * u 1 + a ^ 2 * u 2, u 1 - a * u 2, u 2] :=
  (rfl)

/-- **The projective shear** of `ℝℙ²`, the diffeomorphism `[v] ↦ [σₐ v]` induced by the shear
`σₐ = TauCeti.shearFinThree a`. -/
noncomputable def shearDiffeomorph (a : ℝ) :
    ℙ ℝ (Fin 3 → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, Fin 2 → ℝ)⟯ ℙ ℝ (Fin 3 → ℝ) :=
  mapDiffeomorph (shearFinThree a) ∞

/-- The projective shear sends `[v]` to `[σₐ v]`. -/
@[simp]
theorem shearDiffeomorph_mk (a : ℝ) (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    shearDiffeomorph a (mk ℝ v hv) =
      mk ℝ (shearFinThree a v) ((shearFinThree a).map_ne_zero_iff.2 hv) := by
  unfold shearDiffeomorph
  rw [coe_mapDiffeomorph, map_mk]
  rfl

/-- The inverse of the projective shear sends `[u]` to `[σₐ⁻¹ u]`. -/
@[simp]
theorem shearDiffeomorph_symm_mk (a : ℝ) (u : Fin 3 → ℝ) (hu : u ≠ 0) :
    (shearDiffeomorph a).symm (mk ℝ u hu) =
      mk ℝ ((shearFinThree a).symm u) ((shearFinThree a).symm.map_ne_zero_iff.2 hu) := by
  unfold shearDiffeomorph
  rw [mapDiffeomorph_symm, coe_mapDiffeomorph, map_mk]
  rfl

/-- The shears fix `[e₀]`. -/
private theorem shearDiffeomorph_mk_single_zero (a : ℝ) :
    shearDiffeomorph a (mk ℝ (Pi.single 0 1 : Fin 3 → ℝ) (by simp)) =
      mk ℝ (Pi.single 0 1 : Fin 3 → ℝ) (by simp) := by
  rw [shearDiffeomorph_mk, mk_eq_mk_iff']
  exact ⟨1, by ext i; fin_cases i <;> simp⟩

/-- The shears preserve the line `v 2 = 0`. -/
private theorem shearDiffeomorph_mem_affineOpen_two_iff (a : ℝ)
    (x : ℙ ℝ (Fin 3 → ℝ)) :
    shearDiffeomorph a x ∈ affineOpen 2 ↔ x ∈ affineOpen 2 := by
  induction x using ind with | h v hv =>
  rw [shearDiffeomorph_mk, mk_mem_affineOpen_iff, mk_mem_affineOpen_iff]
  simp

/-- The shear `σₐ` sends `[v]` off the affine open at `0` exactly when `v 0 + a v 1 = 0`. -/
private theorem shearDiffeomorph_mk_notMem_affineOpen_zero_iff (a : ℝ)
    (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    shearDiffeomorph a (mk ℝ v hv) ∉ affineOpen 0 ↔ v 0 + a * v 1 = 0 := by
  rw [shearDiffeomorph_mk, mk_mem_affineOpen_iff]
  simp

/-- The coordinate points `[e₁]` and `[e₀]` of `ℝℙ²` are distinct. -/
private theorem mk_single_one_ne_mk_single_zero :
    mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp) ≠ mk ℝ (Pi.single 0 1 : Fin 3 → ℝ) (by simp) :=
  fun h ↦ absurd (mk_single_injective h) (by decide)

/-- A point of `ℝℙ²` on the lines `v 0 = 0` and `v 2 = 0` is `[e₁]`. -/
private theorem eq_mk_single_one_of_notMem_affineOpen {x : ℙ ℝ (Fin 3 → ℝ)}
    (h0 : x ∉ affineOpen 0) (h2 : x ∉ affineOpen 2) :
    x = mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp) := by
  induction x using ind with | h v hv =>
  rw [mk_mem_affineOpen_iff, not_not] at h0 h2
  rw [mk_eq_mk_iff']
  refine ⟨v 1, ?_⟩
  ext i
  fin_cases i <;> simp [h0, h2]

/-- A point of `ℝℙ²` on the lines `v 0 + v 1 = 0` and `v 0 - v 1 = 0` is `[e₂]`. -/
private theorem eq_mk_single_two_of_add_eq_zero_of_sub_eq_zero {v : Fin 3 → ℝ} (hv : v ≠ 0)
    (h₁ : v 0 + 1 * v 1 = 0) (h₂ : v 0 + -1 * v 1 = 0) :
    mk ℝ v hv = mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp) := by
  rw [mk_eq_mk_iff']
  refine ⟨v 2, ?_⟩
  ext i
  fin_cases i <;> simp <;> linarith

/-- The shear `σ_b` sends the saddle `σₐ⁻¹ [e₁] = [-a : 1 : 0]` of `f ∘ σₐ` to `[b - a : 1 : 0]`,
which lies in the affine open at `0` when `a ≠ b`. -/
private theorem shearDiffeomorph_symm_mk_single_one_mem_affineOpen_zero {a b : ℝ} (hab : a ≠ b) :
    shearDiffeomorph b ((shearDiffeomorph a).symm (mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp))) ∈
      affineOpen 0 := by
  rw [shearDiffeomorph_symm_mk]
  by_contra h
  rw [shearDiffeomorph_mk_notMem_affineOpen_zero_iff] at h
  simp at h
  exact hab (by linarith)

/-- For `a ≠ 0`, the shear moves `[e₂]` to `[0 : a : 1]`, on the line `v 0 = 0`. -/
private theorem shearDiffeomorph_mk_single_two_notMem_affineOpen_zero (a : ℝ) :
    shearDiffeomorph a (mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp)) ∉ affineOpen 0 := by
  rw [shearDiffeomorph_mk_notMem_affineOpen_zero_iff]
  simp

/-- For `a ≠ 0`, the shear does not fix `[e₂]`. -/
private theorem shearDiffeomorph_mk_single_two_ne {a : ℝ} (ha : a ≠ 0) :
    shearDiffeomorph a (mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp)) ≠
      mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp) := by
  rw [shearDiffeomorph_mk, Ne, mk_eq_mk_iff']
  rintro ⟨c, hc⟩
  have h1 := congrFun hc 1
  simp at h1
  exact ha h1.symm

variable {w : Fin 3 → ℝ}

/-- A critical point `z` of `f ∘ σₐ` is sent by `σₐ` to a coordinate point. -/
private theorem exists_shearDiffeomorph_eq_mk_single (hw : Injective w) (a : ℝ)
    {z : ℙ ℝ (Fin 3 → ℝ)}
    (hz : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ)
      (projectiveMomentFunction ℝ w ∘ shearDiffeomorph a) z = 0) :
    ∃ l, shearDiffeomorph a z = mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp) := by
  have h : shearDiffeomorph a z ∈
      criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) :=
    (criticalPointsEquivOfComp (σ := shearDiffeomorph a) rfl
      ⟨z, mem_criticalPoints_iff_mfderiv_eq_zero.2 hz⟩).property
  rw [criticalPoints_projectiveMomentFunction hw] at h
  obtain ⟨l, hl⟩ := h
  exact ⟨l, hl.symm⟩

/-- The Morse index of `f ∘ σₐ` at a point sent to `[eₗ]` is the index of `f` at `[eₗ]`, that is
`l` for increasing weights. -/
private theorem manifoldMorseIndex_comp_shearDiffeomorph (hw : StrictMono w) (a : ℝ)
    {z : ℙ ℝ (Fin 3 → ℝ)} {l : Fin 3}
    (hz : shearDiffeomorph a z = mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp)) :
    manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ)
      (projectiveMomentFunction ℝ w ∘ shearDiffeomorph a) z = l := by
  rw [((shearDiffeomorph a).isLocalDiffeomorph z).manifoldMorseIndex_comp
    (by simp) ((contMDiff_projectiveMomentFunction w).contMDiffAt)
    (hz ▸ mk_single_mem_criticalPoints_projectiveMomentFunction w l), hz,
    manifoldMorseIndex_projectiveMomentFunction_of_strictMono hw, finrank_self, one_mul]

namespace IsAdaptedPseudoGradient

/-! ### Pseudo-gradients of moment functions composed with diffeomorphisms -/

/-- **The moment function of `ℝℙ²` composed with a diffeomorphism is Morse–Smale for every
pseudo-gradient.** For distinct weights and a diffeomorphism `σ` of `ℝℙ²`, the function `f ∘ σ` has
a single critical point whose index is neither `0` nor `2`, the preimage of the saddle of `f`. -/
theorem isMorseSmale_projectiveMomentFunction_comp_real (hw : Injective w)
    (σ : ℙ ℝ (Fin 3 → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, Fin 2 → ℝ)⟯ ℙ ℝ (Fin 3 → ℝ))
    {Y : (x : ℙ ℝ (Fin 3 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x}
    (hY : IsAdaptedPseudoGradient (projectiveMomentFunction ℝ w ∘ σ) Y) : hY.IsMorseSmale := by
  have hf := isMorse_projectiveMomentFunction (𝕜 := ℝ) hw
  refine IsMorseSmale.of_subsingleton ((isMorse_comp_diffeomorph_iff σ).2 hf) ?_
  rintro x ⟨hx, hx0, hx2⟩ y ⟨hy, hy0, hy2⟩
  -- `σ` matches the critical points of `f ∘ σ` with those of `f`, keeping their indices.
  have hcrit (z : ℙ ℝ (Fin 3 → ℝ))
      (hz : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) (projectiveMomentFunction ℝ w ∘ σ) z = 0) :
      σ z ∈ criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) :=
    (criticalPointsEquivOfComp (σ := σ) rfl
      ⟨z, mem_criticalPoints_iff_mfderiv_eq_zero.2 hz⟩).property
  have hind (z : ℙ ℝ (Fin 3 → ℝ))
      (hz : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) (projectiveMomentFunction ℝ w ∘ σ) z = 0) :
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w ∘ σ) z =
        manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) (σ z) :=
    (σ.isLocalDiffeomorph z).manifoldMorseIndex_comp (by simp)
      ((contMDiff_projectiveMomentFunction w).contMDiffAt) (hcrit z hz)
  rw [finrank_fin_fun] at hx2 hy2
  have hsub := subsingleton_setOf_manifoldMorseIndex_projectiveMomentFunction_real hw 1
  have hle (z : ℙ ℝ (Fin 3 → ℝ)) :
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) z ≤ 2 :=
    manifoldMorseIndex_le_finrank.trans_eq (finrank_fin_fun ℝ)
  have h1 (z : ℙ ℝ (Fin 3 → ℝ))
      (hz : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) (projectiveMomentFunction ℝ w ∘ σ) z = 0)
      (hz0 : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w ∘ σ) z ≠ 0)
      (hz2 : manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w ∘ σ) z ≠ 2) :
      σ z ∈ {x | mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) (projectiveMomentFunction ℝ w) x = 0 ∧
        manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) x = 1} := by
    rw [hind z hz] at hz0 hz2
    have := hle (σ z)
    exact ⟨mem_criticalPoints_iff_mfderiv_eq_zero.1 (hcrit z hz), by omega⟩
  exact σ.injective (hsub (h1 x hx hx0 hx2) (h1 y hy hy0 hy2))

/-! ### The stable and unstable manifolds of the shears -/

section Shear

variable {X : (x : ℙ ℝ (Fin 3 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x}
  (hX : IsAdaptedPseudoGradient (projectiveMomentFunction ℝ w) X)
  (hXε : ∀ (ε : Fin 3 → ℤˣ) x,
    mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ε • ·) x (X x) = X (ε • x))

/-- The stable manifolds of `σₐ^* X` are the preimages under `σₐ` of those of `X`. -/
private theorem mem_stableSet_mpullback_iff (a : ℝ) {b y : ℙ ℝ (Fin 3 → ℝ)} :
    y ∈ (hX.mpullback (shearDiffeomorph a)).flow.stableSet b ↔
      shearDiffeomorph a y ∈ hX.flow.stableSet (shearDiffeomorph a b) := by
  rw [← preimage_stableSet_diffeomorph (hX.mpullback (shearDiffeomorph a)) hX
    (fun y ↦ (shearDiffeomorph a).mfderiv_apply_mpullback (by simp) X y) b, mem_preimage]

/-- The unstable manifolds of `σₐ^* X` are the preimages under `σₐ` of those of `X`. -/
private theorem mem_unstableSet_mpullback_iff (a : ℝ) {b y : ℙ ℝ (Fin 3 → ℝ)} :
    y ∈ (hX.mpullback (shearDiffeomorph a)).flow.unstableSet b ↔
      shearDiffeomorph a y ∈ hX.flow.unstableSet (shearDiffeomorph a b) := by
  rw [← preimage_unstableSet_diffeomorph (hX.mpullback (shearDiffeomorph a)) hX
    (fun y ↦ (shearDiffeomorph a).mfderiv_apply_mpullback (by simp) X y) b, mem_preimage]

/-- For increasing weights, `[e₀]` is the minimum. -/
private theorem lt_apply_zero_of_ne (hw : StrictMono w) {l : Fin 3} (hl : l ≠ 0) : w 0 < w l :=
  hw (Fin.pos_iff_ne_zero.2 hl)

/-- For increasing weights, `[e₂]` is the maximum. -/
private theorem apply_lt_apply_two_of_ne (hw : StrictMono w) {l : Fin 3} (hl : l ≠ 2) :
    w l < w 2 :=
  hw (by revert l; decide)

include hXε in
/-- A point flowing under `σₐ^* X` to a critical point not sent to `[e₀]` lies on the line
`v 0 + a v 1 = 0`. -/
private theorem notMem_affineOpen_zero_of_mem_stableSet_mpullback (hw : StrictMono w) (a : ℝ)
    {b y : ℙ ℝ (Fin 3 → ℝ)}
    (hb : shearDiffeomorph a b ≠ Projectivization.mk ℝ (Pi.single 0 1 : Fin 3 → ℝ) (by simp))
    (hy : y ∈ (hX.mpullback (shearDiffeomorph a)).flow.stableSet b) :
    shearDiffeomorph a y ∉ affineOpen 0 :=
  hX.notMem_affineOpen_of_mem_stableSet_projectiveMomentFunction_real hXε hw.injective
    (fun _ hl ↦ lt_apply_zero_of_ne hw hl) hb ((mem_stableSet_mpullback_iff hX a).1 hy)

/-- The stable manifold of the minimum of `f ∘ σₐ` is open: its tangent spaces are everything. -/
private theorem span_mtangentConeAt_stableSet_mpullback_eq_top (hw : StrictMono w) (a : ℝ)
    {b y : ℙ ℝ (Fin 3 → ℝ)}
    (hb : shearDiffeomorph a b = Projectivization.mk ℝ (Pi.single 0 1 : Fin 3 → ℝ) (by simp))
    (hy : y ∈ (hX.mpullback (shearDiffeomorph a)).flow.stableSet b) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
      ((hX.mpullback (shearDiffeomorph a)).flow.stableSet b) y) = ⊤ := by
  have h := finrank_span_mtangentConeAt_stableSet_add_manifoldMorseIndex
    (hX.mpullback (shearDiffeomorph a)) hy
  rw [manifoldMorseIndex_comp_shearDiffeomorph hw a hb] at h
  exact Submodule.eq_top_of_finrank_eq (by simpa using h)

/-- The stable manifold of the saddle of `f ∘ σₐ` is one-dimensional. -/
private theorem finrank_span_mtangentConeAt_stableSet_mpullback (hw : StrictMono w) (a : ℝ)
    {b y : ℙ ℝ (Fin 3 → ℝ)}
    (hb : shearDiffeomorph a b = Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp))
    (hy : y ∈ (hX.mpullback (shearDiffeomorph a)).flow.stableSet b) :
    finrank ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
      ((hX.mpullback (shearDiffeomorph a)).flow.stableSet b) y)) = 1 := by
  have h := finrank_span_mtangentConeAt_stableSet_add_manifoldMorseIndex
    (hX.mpullback (shearDiffeomorph a)) hy
  rw [manifoldMorseIndex_comp_shearDiffeomorph hw a hb, finrank_fin_fun] at h
  simpa using h

/-- The stable manifold of the maximum of `f ∘ σₐ` is the maximum. -/
private theorem eq_of_mem_stableSet_mpullback (hw : StrictMono w) (a : ℝ)
    {b y : ℙ ℝ (Fin 3 → ℝ)}
    (hb : shearDiffeomorph a b = Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp))
    (hy : y ∈ (hX.mpullback (shearDiffeomorph a)).flow.stableSet b) : y = b := by
  have hf := (isMorse_comp_diffeomorph_iff (shearDiffeomorph a)).2
    (isMorse_projectiveMomentFunction (𝕜 := ℝ) hw.injective)
  have h := isMorseSmale_projectiveMomentFunction_comp_real hw.injective (shearDiffeomorph a)
    (hX.mpullback (shearDiffeomorph a))
  have hcrit :
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) (projectiveMomentFunction ℝ w ∘ (shearDiffeomorph a)) b = 0 :=
    (hX.mpullback (shearDiffeomorph a)).mfderiv_eq_zero_of_mem_stableSet hy
  rw [h.stableSet_eq_singleton_of_manifoldMorseIndex_eq_finrank hf hcrit (by
    rw [manifoldMorseIndex_comp_shearDiffeomorph hw a hb, finrank_fin_fun]; rfl)] at hy
  exact hy

/-- The coordinate points of `ℝℙ²` are critical points of the moment function. -/
private theorem mfderiv_projectiveMomentFunction_mk_single (l : Fin 3) :
    mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) (projectiveMomentFunction ℝ w)
      (Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp)) = 0 :=
  mem_criticalPoints_iff_mfderiv_eq_zero.1
    (mk_single_mem_criticalPoints_projectiveMomentFunction (𝕜 := ℝ) w l)

/-- The preimage `σₐ⁻¹ [eₗ]` of a coordinate point is a critical point of `f ∘ σₐ`. -/
private theorem mfderiv_comp_shearDiffeomorph_symm (a : ℝ) (l : Fin 3) :
    mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) (projectiveMomentFunction ℝ w ∘ shearDiffeomorph a)
      ((shearDiffeomorph a).symm (Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp))) =
      0 :=
  mem_criticalPoints_iff_mfderiv_eq_zero.1
    ((criticalPointsEquivOfComp (σ := shearDiffeomorph a) rfl).symm
      ⟨_, mk_single_mem_criticalPoints_projectiveMomentFunction (𝕜 := ℝ) w l⟩).property

include hXε in
/-- **Transversality at the saddle of a leaf.** The saddle `q = σₐ⁻¹ [e₁]` of `f ∘ σₐ` lies on the
line `v 2 = 0` swept out by the unstable manifold of the saddle `[e₁]` of `X`, which contains the
unstable manifold of `q` for `σₐ^* X`. So at `q` the tangent spaces of `W^u_X([e₁])` and of
`W^s_{σₐ^* X}(q)` are those of the unstable and stable manifolds of `q`, which span. -/
private theorem span_mtangentConeAt_unstableSet_sup_stableSet_mpullback (hw : StrictMono w)
    (a : ℝ) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
        (hX.flow.unstableSet (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp)))
        ((shearDiffeomorph a).symm (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp)))) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
        ((hX.mpullback (shearDiffeomorph a)).flow.stableSet
          ((shearDiffeomorph a).symm (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp))))
        ((shearDiffeomorph a).symm
          (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp)))) = ⊤ := by
  set q := (shearDiffeomorph a).symm (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp))
  have hσq : shearDiffeomorph a q = Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp) :=
    (shearDiffeomorph a).apply_symm_apply _
  have hf := isMorse_projectiveMomentFunction (𝕜 := ℝ) hw.injective
  have hfσ := (isMorse_comp_diffeomorph_iff (shearDiffeomorph a)).2 hf
  have h := hX.isMorseSmale_projectiveMomentFunction_real hw.injective
  have hind (l : Fin 3) := manifoldMorseIndex_projectiveMomentFunction_of_strictMono (𝕜 := ℝ) hw l
  -- The unstable manifold of `q` for `σₐ^* X` lies in the unstable manifold of `[e₁]` for `X`.
  have hsub : (hX.mpullback (shearDiffeomorph a)).flow.unstableSet q ⊆
      hX.flow.unstableSet (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp)) := by
    intro z hz
    have hσz := (mem_unstableSet_mpullback_iff hX a).1 hz
    rw [hσq] at hσz
    have hz2 : z ∉ affineOpen 2 := by
      rw [← shearDiffeomorph_mem_affineOpen_two_iff a]
      exact hX.notMem_affineOpen_of_mem_unstableSet_projectiveMomentFunction_real hXε
        hw.injective (fun _ hl ↦ apply_lt_apply_two_of_ne hw hl)
        (fun h ↦ by simpa using mk_single_injective h) hσz
    obtain ⟨c, hc, hzc⟩ := hX.exists_mem_unstableSet z
    have hc' := mem_criticalPoints_iff_mfderiv_eq_zero.2 hc
    rw [criticalPoints_projectiveMomentFunction hw.injective] at hc'
    obtain ⟨l, hl⟩ := hc'
    subst hl
    dsimp only at hzc
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 by fin_cases l <;> simp) with rfl | rfl | rfl
    · -- From the minimum only the minimum comes, and `σₐ` fixes it.
      rw [h.unstableSet_eq_singleton_of_manifoldMorseIndex_eq_zero hf
        (mfderiv_projectiveMomentFunction_mk_single 0) (by simpa using hind 0)] at hzc
      rw [mem_singleton_iff.1 hzc, shearDiffeomorph_mk_single_zero] at hσz
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      exact absurd (mk_single_injective (hX.eq_of_mem_unstableSet_of_mfderiv_eq_zero
        (mfderiv_projectiveMomentFunction_mk_single 0) hσz)) h01
    · exact hzc
    · rw [hX.unstableSet_mk_single_projectiveMomentFunction_real hXε hw.injective
        (fun _ hl ↦ apply_lt_apply_two_of_ne hw hl)] at hzc
      exact absurd hzc hz2
  have hqq : q ∈ (hX.mpullback (shearDiffeomorph a)).flow.unstableSet q :=
    ((hX.mpullback (shearDiffeomorph a)).mem_unstableSet_inter_stableSet_self
      (mfderiv_comp_shearDiffeomorph_symm a 1)).1
  -- Both unstable manifolds are one-dimensional at `q`, so they have the same tangent space.
  have h₁ := (hX.mpullback (shearDiffeomorph a)).finrank_span_mtangentConeAt_unstableSet hfσ hqq
  rw [manifoldMorseIndex_comp_shearDiffeomorph hw a hσq] at h₁
  have h₂ := hX.finrank_span_mtangentConeAt_unstableSet hf (hsub hqq)
  rw [hind] at h₂
  have heq := Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (mtangentConeAt_mono hsub q))
    (h₁.trans (by simpa using h₂.symm))
  rw [← heq]
  exact span_mtangentConeAt_unstableSet_sup_span_mtangentConeAt_stableSet_self
    (hX.mpullback (shearDiffeomorph a)) hfσ (mfderiv_comp_shearDiffeomorph_symm a 1)

include hXε in
/-- At `[e₂]`, read in the affine chart at `2`, the stable manifold of a critical point of `f ∘ σₐ`
other than its minimum is tangent to the line `z 0 + a z 1 = 0`. -/
private theorem span_mtangentConeAt_stableSet_mpullback_le_ker (hw : StrictMono w) (a : ℝ)
    {b : ℙ ℝ (Fin 3 → ℝ)}
    (hb : shearDiffeomorph a b ≠ Projectivization.mk ℝ (Pi.single 0 1 : Fin 3 → ℝ) (by simp)) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
        ((hX.mpullback (shearDiffeomorph a)).flow.stableSet b)
        (Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp))) ≤
      LinearMap.ker ((LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) + a • LinearMap.proj 1) := by
  rw [Submodule.span_le, mtangentConeAt_eq_tangentConeAt_chartAt, chartAt_mk_single,
    coe_affineOpenPartialHomeomorph, affineChart_mk_single]
  refine (tangentConeAt_mono fun z hz ↦ ?_).trans
    ((LinearMap.ker _).tangentConeAt_eq (Submodule.isClosed_of_finiteDimensional _)
      (zero_mem _)).subset
  have h := notMem_affineOpen_zero_of_mem_stableSet_mpullback hX hXε hw a hb hz
  rw [coe_affineOpenPartialHomeomorph_symm, affineChart_symm_apply,
    shearDiffeomorph_mk_notMem_affineOpen_zero_iff] at h
  have h0 : Fin.insertNth (α := fun _ ↦ ℝ) (2 : Fin 3) 1 z 0 = z 0 := rfl
  have h1 : Fin.insertNth (α := fun _ ↦ ℝ) (2 : Fin 3) 1 z 1 = z 1 := rfl
  rw [h0, h1] at h
  simpa using h

include hXε in
/-- **Transversality at the maximum of the root.** The stable manifolds of the saddles of the two
leaves `σ₁^* X` and `σ₋₁^* X` are transverse at `[e₂]`: their tangent lines there are
`z 0 + z 1 = 0` and `z 0 - z 1 = 0`. -/
private theorem span_mtangentConeAt_stableSet_mpullback_sup_eq_top (hw : StrictMono w)
    {b c : ℙ ℝ (Fin 3 → ℝ)}
    (hb : shearDiffeomorph 1 b = Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp))
    (hc : shearDiffeomorph (-1) c = Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp))
    (hb₂ : Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp) ∈
      (hX.mpullback (shearDiffeomorph 1)).flow.stableSet b)
    (hc₂ : Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp) ∈
      (hX.mpullback (shearDiffeomorph (-1))).flow.stableSet c) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
        ((hX.mpullback (shearDiffeomorph 1)).flow.stableSet b)
        (Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp))) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
        ((hX.mpullback (shearDiffeomorph (-1))).flow.stableSet c)
        (Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp))) = ⊤ := by
  have hne := mk_single_one_ne_mk_single_zero
  have hle₁ := span_mtangentConeAt_stableSet_mpullback_le_ker hX hXε hw 1 (hb ▸ hne)
  have hle₂ := span_mtangentConeAt_stableSet_mpullback_le_ker hX hXε hw (-1) (hc ▸ hne)
  have hf₁ := finrank_span_mtangentConeAt_stableSet_mpullback hX hw 1 hb hb₂
  have hf₂ := finrank_span_mtangentConeAt_stableSet_mpullback hX hw (-1) hc hc₂
  -- The two tangent lines meet only at `0`.
  have hinf : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
        ((hX.mpullback (shearDiffeomorph 1)).flow.stableSet b)
        (Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp))) ⊓
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
        ((hX.mpullback (shearDiffeomorph (-1))).flow.stableSet c)
        (Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp))) = ⊥ := by
    refine eq_bot_iff.2 fun z hz ↦ ?_
    have h₁ := hle₁ hz.1
    have h₂ := hle₂ hz.2
    simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul] at h₁ h₂
    rw [Submodule.mem_bot]
    ext i
    fin_cases i <;> simp <;> linarith
  refine Submodule.eq_top_of_finrank_eq ?_
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
        ((hX.mpullback (shearDiffeomorph 1)).flow.stableSet b)
        (Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp))))
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
        ((hX.mpullback (shearDiffeomorph (-1))).flow.stableSet c)
        (Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp))))
  rw [hinf, finrank_bot, hf₁, hf₂] at h
  rw [finrank_fin_fun]
  omega

include hXε in
/-- For `a ≠ 0`, the point `σₐ [e₂] = [0 : a : 1]` flows under `X` to the saddle `[e₁]`. -/
private theorem shearDiffeomorph_mk_single_two_mem_stableSet (hw : StrictMono w) {a : ℝ}
    (ha : a ≠ 0) :
    shearDiffeomorph a (Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp)) ∈
      hX.flow.stableSet (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp)) := by
  have hf := isMorse_projectiveMomentFunction (𝕜 := ℝ) hw.injective
  have h := hX.isMorseSmale_projectiveMomentFunction_real hw.injective
  obtain ⟨c, hc, hzc⟩ := hX.exists_mem_stableSet
    (shearDiffeomorph a (Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp)))
  have hc' := mem_criticalPoints_iff_mfderiv_eq_zero.2 hc
  rw [criticalPoints_projectiveMomentFunction hw.injective] at hc'
  obtain ⟨l, hl⟩ := hc'
  subst hl
  dsimp only at hzc
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 by fin_cases l <;> simp) with rfl | rfl | rfl
  · rw [hX.stableSet_mk_single_projectiveMomentFunction_real hXε hw.injective
      (fun _ hl ↦ lt_apply_zero_of_ne hw hl)] at hzc
    exact absurd hzc (shearDiffeomorph_mk_single_two_notMem_affineOpen_zero a)
  · exact hzc
  · rw [h.stableSet_eq_singleton_of_manifoldMorseIndex_eq_finrank hf
      (mfderiv_projectiveMomentFunction_mk_single 2)
      (by rw [manifoldMorseIndex_projectiveMomentFunction_of_strictMono hw]; simp)] at hzc
    exact absurd hzc (shearDiffeomorph_mk_single_two_ne ha)

/-- A critical point of `f ∘ σₐ` lies only on its own stable manifold for `σₐ^* X`. -/
private theorem eq_of_mem_stableSet_mpullback_of_mfderiv_eq_zero (a : ℝ) {b y : ℙ ℝ (Fin 3 → ℝ)}
    (hy : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) (projectiveMomentFunction ℝ w ∘ shearDiffeomorph a) y = 0)
    (hyb : y ∈ (hX.mpullback (shearDiffeomorph a)).flow.stableSet b) : b = y :=
  by_contra fun hne ↦ disjoint_left.1 (Flow.disjoint_stableSet hne) hyb
    ((hX.mpullback (shearDiffeomorph a)).mem_unstableSet_inter_stableSet_self hy).2

include hXε in
/-- A point on the line `v 2 = 0` flowing under `σₐ^* X` to a critical point other than the minimum
of `f ∘ σₐ` is the saddle `σₐ⁻¹ [e₁]`, which it then flows to. -/
private theorem eq_symm_of_mem_stableSet_mpullback (hw : StrictMono w) (a : ℝ)
    {b y : ℙ ℝ (Fin 3 → ℝ)} {l : Fin 3} (hl : l ≠ 0)
    (hlb : shearDiffeomorph a b = Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp))
    (hyb : y ∈ (hX.mpullback (shearDiffeomorph a)).flow.stableSet b) (hy2 : y ∉ affineOpen 2) :
    y = (shearDiffeomorph a).symm (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp)) ∧
      b = (shearDiffeomorph a).symm
        (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp)) := by
  have hy0 := notMem_affineOpen_zero_of_mem_stableSet_mpullback hX hXε hw a
    (hlb ▸ fun h ↦ hl (mk_single_injective h)) hyb
  have hσy := eq_mk_single_one_of_notMem_affineOpen hy0
    ((shearDiffeomorph_mem_affineOpen_two_iff a y).not.2 hy2)
  have hy : y = (shearDiffeomorph a).symm
      (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp)) := by
    rw [← hσy, Diffeomorph.symm_apply_apply]
  refine ⟨hy, (eq_of_mem_stableSet_mpullback_of_mfderiv_eq_zero hX a ?_ hyb).trans hy⟩
  rw [hy]
  exact mfderiv_comp_shearDiffeomorph_symm a 1

/-- A leaf `σₐ^* X`, `a ≠ 0`, whose stable manifold of a critical point `b` other than its minimum
contains `[e₂]`, ends at its saddle: its maximum `σₐ⁻¹ [e₂]` is not `[e₂]`. -/
private theorem eq_one_of_mk_single_two_mem_stableSet_mpullback (hw : StrictMono w) {a : ℝ}
    (ha : a ≠ 0) {b : ℙ ℝ (Fin 3 → ℝ)} {l : Fin 3} (hl : l ≠ 0)
    (hlb : shearDiffeomorph a b = Projectivization.mk ℝ (Pi.single l 1 : Fin 3 → ℝ) (by simp))
    (hb : (Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp)) ∈
      (hX.mpullback (shearDiffeomorph a)).flow.stableSet b) : l = 1 := by
  rcases (show l = 1 ∨ l = 2 by fin_cases l <;> simp_all) with h1 | rfl
  · exact h1
  obtain rfl := eq_of_mem_stableSet_mpullback hX hw a hlb hb
  exact absurd hlb (shearDiffeomorph_mk_single_two_ne ha)

include hXε in
/-- **Transversality on the unstable manifold of the saddle of the root.** A point of the line
`v 2 = 0` on the stable manifolds of the two leaves lies on the line of at most one of them, and
then it is the saddle of that leaf. -/
private theorem transverse_of_mem_unstableSet_mk_single_one (hw : StrictMono w)
    {b c y : ℙ ℝ (Fin 3 → ℝ)} {lb lc : Fin 3}
    (hlb : shearDiffeomorph 1 b = Projectivization.mk ℝ (Pi.single lb 1 : Fin 3 → ℝ) (by simp))
    (hlc : shearDiffeomorph (-1) c = Projectivization.mk ℝ (Pi.single lc 1 : Fin 3 → ℝ) (by simp))
    (hyp : y ∈ hX.flow.unstableSet (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp)))
    (hyb : y ∈ (hX.mpullback (shearDiffeomorph 1)).flow.stableSet b)
    (hyc : y ∈ (hX.mpullback (shearDiffeomorph (-1))).flow.stableSet c) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
          (hX.flow.unstableSet (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp))) y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
          ((hX.mpullback (shearDiffeomorph 1)).flow.stableSet b) y) = ⊤ ∧
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
            (hX.flow.unstableSet (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp))) y) ⊓
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
            ((hX.mpullback (shearDiffeomorph 1)).flow.stableSet b) y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
          ((hX.mpullback (shearDiffeomorph (-1))).flow.stableSet c) y) = ⊤ := by
  have hy2 : y ∉ affineOpen 2 :=
    hX.notMem_affineOpen_of_mem_unstableSet_projectiveMomentFunction_real hXε hw.injective
      (fun _ hl ↦ apply_lt_apply_two_of_ne hw hl)
      (fun h' ↦ absurd (mk_single_injective h') (by decide)) hyp
  have hc0 (h0 : lc = 0) :=
    span_mtangentConeAt_stableSet_mpullback_eq_top hX hw (-1) (h0 ▸ hlc) hyc
  rcases eq_or_ne lb 0 with h0b | h0b
  · rw [span_mtangentConeAt_stableSet_mpullback_eq_top hX hw 1 (h0b ▸ hlb) hyb]
    rcases eq_or_ne lc 0 with h0c | h0c
    · rw [hc0 h0c]
      simp
    -- `y` is the saddle of the second leaf.
    obtain ⟨rfl, rfl⟩ := eq_symm_of_mem_stableSet_mpullback hX hXε hw (-1) h0c hlc hyc hy2
    rw [sup_top_eq, inf_top_eq]
    exact ⟨rfl, span_mtangentConeAt_unstableSet_sup_stableSet_mpullback hX hXε hw (-1)⟩
  -- `y` is the saddle of the first leaf, which the second leaf sends to its minimum.
  obtain ⟨rfl, rfl⟩ := eq_symm_of_mem_stableSet_mpullback hX hXε hw 1 h0b hlb hyb hy2
  have h0c : lc = 0 := by_contra fun h0 ↦ notMem_affineOpen_zero_of_mem_stableSet_mpullback hX
    hXε hw (-1) (hlc ▸ fun h' ↦ h0 (mk_single_injective h')) hyc
    (shearDiffeomorph_symm_mk_single_one_mem_affineOpen_zero (by norm_num))
  rw [hc0 h0c, sup_top_eq]
  exact ⟨span_mtangentConeAt_unstableSet_sup_stableSet_mpullback hX hXε hw 1, rfl⟩

include hXε in
/-- **Transversality on the unstable manifold of the maximum of the root.** The stable manifolds of
the two leaves are transverse at each of their common points: off the minima of the leaves this is
the point `[e₂]` where their lines cross. -/
private theorem transverse_of_mem_unstableSet_mk_single_two (hw : StrictMono w)
    {b c y : ℙ ℝ (Fin 3 → ℝ)} {lb lc : Fin 3}
    (hlb : shearDiffeomorph 1 b = Projectivization.mk ℝ (Pi.single lb 1 : Fin 3 → ℝ) (by simp))
    (hlc : shearDiffeomorph (-1) c = Projectivization.mk ℝ (Pi.single lc 1 : Fin 3 → ℝ) (by simp))
    (hyb : y ∈ (hX.mpullback (shearDiffeomorph 1)).flow.stableSet b)
    (hyc : y ∈ (hX.mpullback (shearDiffeomorph (-1))).flow.stableSet c) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
        ((hX.mpullback (shearDiffeomorph 1)).flow.stableSet b) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
        ((hX.mpullback (shearDiffeomorph (-1))).flow.stableSet c) y) = ⊤ := by
  rcases eq_or_ne lb 0 with h0b | h0b
  · rw [span_mtangentConeAt_stableSet_mpullback_eq_top hX hw 1 (h0b ▸ hlb) hyb, top_sup_eq]
  rcases eq_or_ne lc 0 with h0c | h0c
  · rw [span_mtangentConeAt_stableSet_mpullback_eq_top hX hw (-1) (h0c ▸ hlc) hyc, sup_top_eq]
  -- Both leaves end away from their minima, so `y` lies on both lines: `y = [e₂]`.
  have hb' := notMem_affineOpen_zero_of_mem_stableSet_mpullback hX hXε hw 1
    (hlb ▸ fun h' ↦ h0b (mk_single_injective h')) hyb
  have hc' := notMem_affineOpen_zero_of_mem_stableSet_mpullback hX hXε hw (-1)
    (hlc ▸ fun h' ↦ h0c (mk_single_injective h')) hyc
  have hye : y = Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp) := by
    induction y using ind with | h v hv =>
    rw [shearDiffeomorph_mk_notMem_affineOpen_zero_iff] at hb' hc'
    exact eq_mk_single_two_of_add_eq_zero_of_sub_eq_zero hv hb' hc'
  subst hye
  -- Neither leaf ends at its maximum, so both end at their saddles.
  obtain rfl := eq_one_of_mk_single_two_mem_stableSet_mpullback hX hw one_ne_zero h0b hlb hyb
  obtain rfl := eq_one_of_mk_single_two_mem_stableSet_mpullback hX hw (by norm_num) h0c hlc hyc
  exact span_mtangentConeAt_stableSet_mpullback_sup_eq_top hX hXε hw hlb hlc hyb hyc

include hXε in
/-- **The root `X` and its two shears form a Morse–Smale triple.** For increasing weights and an
adapted pseudo-gradient `X` of the moment function on `ℝℙ²` commuting with the sign changes, the
Y-slices of `X` with its pullbacks `σ₁^* X` and `σ₋₁^* X` along the projective shears are
transverse. -/
theorem isMorseSmaleTriple_mpullback_shearDiffeomorph (hw : StrictMono w) :
    IsMorseSmaleTriple hX (hX.mpullback (shearDiffeomorph 1))
      (hX.mpullback (shearDiffeomorph (-1))) := by
  rw [isMorseSmaleTriple_iff]
  intro p b c y hy
  obtain ⟨hyp, hyb, hyc⟩ := (hX.mem_morseYSlice _ _).1 hy
  have hf := isMorse_projectiveMomentFunction (𝕜 := ℝ) hw.injective
  have hind (l : Fin 3) := manifoldMorseIndex_projectiveMomentFunction_of_strictMono (𝕜 := ℝ) hw l
  -- The critical points at the ends of the three edges are coordinate points, up to the shears.
  have hp := mem_criticalPoints_iff_mfderiv_eq_zero.2 (hX.mfderiv_eq_zero_of_mem_unstableSet hyp)
  rw [criticalPoints_projectiveMomentFunction hw.injective] at hp
  obtain ⟨lp, hlp⟩ := hp
  subst hlp
  dsimp only at hyp ⊢
  obtain ⟨lb, hlb⟩ := exists_shearDiffeomorph_eq_mk_single hw.injective 1
    ((hX.mpullback (shearDiffeomorph 1)).mfderiv_eq_zero_of_mem_stableSet hyb)
  obtain ⟨lc, hlc⟩ := exists_shearDiffeomorph_eq_mk_single hw.injective (-1)
    ((hX.mpullback (shearDiffeomorph (-1))).mfderiv_eq_zero_of_mem_stableSet hyc)
  rcases (show lp = 0 ∨ lp = 1 ∨ lp = 2 by fin_cases lp <;> simp) with rfl | rfl | rfl
  · -- The root starts at the minimum `[e₀]`, fixed by the shears: both leaves end at minima,
    -- whose stable manifolds are open.
    rw [(hX.isMorseSmale_projectiveMomentFunction_real hw.injective
      ).unstableSet_eq_singleton_of_manifoldMorseIndex_eq_zero hf
      (mfderiv_projectiveMomentFunction_mk_single 0) (by simpa using hind 0)] at hyp
    obtain rfl := mem_singleton_iff.1 hyp
    have hmem (a : ℝ) : shearDiffeomorph a
        (Projectivization.mk ℝ (Pi.single 0 1 : Fin 3 → ℝ) (by simp)) ∈ affineOpen 0 := by
      rw [shearDiffeomorph_mk_single_zero]
      exact (mk_single_mem_affineOpen_iff 0 0).2 rfl
    have h0b : lb = 0 := by_contra fun h0 ↦ notMem_affineOpen_zero_of_mem_stableSet_mpullback hX
      hXε hw 1 (hlb ▸ fun h' ↦ h0 (mk_single_injective h')) hyb (hmem 1)
    have h0c : lc = 0 := by_contra fun h0 ↦ notMem_affineOpen_zero_of_mem_stableSet_mpullback hX
      hXε hw (-1) (hlc ▸ fun h' ↦ h0 (mk_single_injective h')) hyc (hmem (-1))
    rw [span_mtangentConeAt_stableSet_mpullback_eq_top hX hw 1 (h0b ▸ hlb) hyb,
      span_mtangentConeAt_stableSet_mpullback_eq_top hX hw (-1) (h0c ▸ hlc) hyc]
    simp
  · exact transverse_of_mem_unstableSet_mk_single_one hX hXε hw hlb hlc hyp hyb hyc
  · -- The root starts at the maximum, whose unstable manifold is open.
    have hU : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 2 → ℝ)
        (hX.flow.unstableSet (Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp))) y) =
          ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [hX.finrank_span_mtangentConeAt_unstableSet hf hyp, hind]
        simp)
    rw [hU, top_sup_eq, top_inf_eq]
    exact ⟨rfl, transverse_of_mem_unstableSet_mk_single_two hX hXε hw hlb hlc hyb hyc⟩

include hXε in
/-- **The Y-flow lines from the maximum to the two saddles.** For the root `X` and its shears
`σ₁^* X` and `σ₋₁^* X`, the only Y-flow line from the maximum `[e₂]` of `f` to the saddles
`σ₁⁻¹ [e₁]` and `σ₋₁⁻¹ [e₁]` is the constant one at `[e₂]`: the stable manifolds of the two saddles
lie on the lines `v 0 + v 1 = 0` and `v 0 - v 1 = 0`, which meet at `[e₂]`. -/
theorem morseYSlice_mpullback_shearDiffeomorph (hw : StrictMono w) :
    hX.morseYSlice (hX.mpullback (shearDiffeomorph 1)) (hX.mpullback (shearDiffeomorph (-1)))
      (Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp))
      ((shearDiffeomorph 1).symm (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp)))
      ((shearDiffeomorph (-1)).symm (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp))) =
        {Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp)} := by
  have hne := mk_single_one_ne_mk_single_zero
  ext y
  rw [mem_morseYSlice, mem_singleton_iff]
  constructor
  · rintro ⟨-, hyb, hyc⟩
    have h₁ := notMem_affineOpen_zero_of_mem_stableSet_mpullback hX hXε hw 1
      (by rwa [Diffeomorph.apply_symm_apply]) hyb
    have h₂ := notMem_affineOpen_zero_of_mem_stableSet_mpullback hX hXε hw (-1)
      (by rwa [Diffeomorph.apply_symm_apply]) hyc
    induction y using ind with | h v hv =>
    rw [shearDiffeomorph_mk_notMem_affineOpen_zero_iff] at h₁ h₂
    exact eq_mk_single_two_of_add_eq_zero_of_sub_eq_zero hv h₁ h₂
  · rintro rfl
    refine ⟨(hX.mem_unstableSet_inter_stableSet_self
      (mfderiv_projectiveMomentFunction_mk_single 2)).1, ?_, ?_⟩
    · rw [mem_stableSet_mpullback_iff hX, Diffeomorph.apply_symm_apply]
      exact shearDiffeomorph_mk_single_two_mem_stableSet hX hXε hw one_ne_zero
    · rw [mem_stableSet_mpullback_iff hX, Diffeomorph.apply_symm_apply]
      exact shearDiffeomorph_mk_single_two_mem_stableSet hX hXε hw (by norm_num)

/-- The saddle `σₐ⁻¹ [e₁]` is the only critical point of index `1` of `f ∘ σₐ`. -/
private theorem exists_forall_eq_manifoldMorseIndex_comp_shearDiffeomorph_eq_one
    (hw : StrictMono w) (a : ℝ) :
    ∃ q₀ : {q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w ∘
      shearDiffeomorph a) // manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ)
        (projectiveMomentFunction ℝ w ∘ shearDiffeomorph a) q = 1},
      (q₀ : ℙ ℝ (Fin 3 → ℝ)) =
        (shearDiffeomorph a).symm (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp)) ∧
        ∀ q, q = q₀ := by
  have heq (q : {q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w ∘
      shearDiffeomorph a) // manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ)
        (projectiveMomentFunction ℝ w ∘ shearDiffeomorph a) q = 1}) :
      (q : ℙ ℝ (Fin 3 → ℝ)) =
        (shearDiffeomorph a).symm
          (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp)) := by
    obtain ⟨l, hl⟩ := exists_shearDiffeomorph_eq_mk_single hw.injective a
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 q.val.property)
    have h1 := q.property
    rw [manifoldMorseIndex_comp_shearDiffeomorph hw a hl] at h1
    obtain rfl : l = 1 := Fin.ext h1
    rw [← hl, Diffeomorph.symm_apply_apply]
  refine ⟨⟨⟨(shearDiffeomorph a).symm (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ) (by simp)),
    mem_criticalPoints_iff_mfderiv_eq_zero.2 (mfderiv_comp_shearDiffeomorph_symm a 1)⟩, ?_⟩,
    rfl, fun q ↦ Subtype.ext (Subtype.ext (heq q))⟩
  rw [manifoldMorseIndex_comp_shearDiffeomorph hw a (Diffeomorph.apply_symm_apply _ _)]
  rfl

/-- A nonzero linear form on the `𝔽₂`-vector space spanned by a single point `q₀` takes the value
`1` at `q₀`. -/
private theorem down_apply_single_eq_one {S : Type*} {q₀ : S} (huniq : ∀ q, q = q₀)
    {a : (S →₀ ZMod 2) →ₗ[ZMod 2] ULift (ZMod 2)} (ha : a ≠ 0) :
    (a (Finsupp.single q₀ 1)).down = 1 := by
  by_contra h1
  have h0 : a (Finsupp.single q₀ 1) = 0 := ULift.ext (by
    generalize (a (Finsupp.single q₀ 1)).down = x at h1 ⊢
    revert x
    decide)
  refine ha (Finsupp.lhom_ext fun q c ↦ ?_)
  rw [huniq q, ← Finsupp.smul_single_one, map_smul, h0, smul_zero, LinearMap.zero_apply]


include hXε in
/-- The cup product `a ∪ b` of nonzero cocycles of degree one of the two leaves is not a
coboundary of the root: it takes the value `1` at the maximum `[e₂]`, which counts the single
Y-flow line there, while coboundaries vanish there since the Morse boundary of `f` does. -/
private theorem morseCochainComplex_d_ne_morseCochainCupProduct (hw : StrictMono w)
    (h₀ : hX.IsMorseSmale) (h₁ : (hX.mpullback (shearDiffeomorph 1)).IsMorseSmale)
    (h₂ : (hX.mpullback (shearDiffeomorph (-1))).IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (hf₁ : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w ∘ shearDiffeomorph 1))
    (hf₂ : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w ∘ shearDiffeomorph (-1)))
    {a : (h₁.morseCochainComplex hf₁).X 1} {b : (h₂.morseCochainComplex hf₂).X 1} (ha : a ≠ 0)
    (hb : b ≠ 0) (z : (h₀.morseCochainComplex hf₀).X 1) :
    (h₀.morseCochainComplex hf₀).d 1 2 z ≠
      IsMorseSmale.morseCochainCupProduct h₀ h₁ h₂ hf₀ hf₁ hf₂ 1 1 2 rfl a b := by
  classical
  intro hcup
  -- The critical points of the Y-flow line, and the only saddles of the leaves.
  let p₂ : {p : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) //
      manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w) p = 2} :=
    ⟨⟨Projectivization.mk ℝ (Pi.single 2 1 : Fin 3 → ℝ) (by simp),
      mk_single_mem_criticalPoints_projectiveMomentFunction w 2⟩, by
      rw [manifoldMorseIndex_projectiveMomentFunction_of_strictMono hw]
      simp⟩
  obtain ⟨q₁, hq₁, huniq₁⟩ := exists_forall_eq_manifoldMorseIndex_comp_shearDiffeomorph_eq_one hw 1
  obtain ⟨q₂, hq₂, huniq₂⟩ :=
    exists_forall_eq_manifoldMorseIndex_comp_shearDiffeomorph_eq_one hw (-1)
  have := hf₁.finite_criticalPoints.to_subtype
  have := hf₂.finite_criticalPoints.to_subtype
  let : Fintype {q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w ∘
      shearDiffeomorph 1) // manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ)
        (projectiveMomentFunction ℝ w ∘ shearDiffeomorph 1) q = 1} := Fintype.ofFinite _
  let : Fintype {q : criticalPoints 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w ∘
      shearDiffeomorph (-1)) // manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ)
        (projectiveMomentFunction ℝ w ∘ shearDiffeomorph (-1)) q = 1} := Fintype.ofFinite _
  -- The cup product counts the single Y-flow line at `[e₂]`, while the coboundary vanishes there.
  have hval := IsMorseSmale.morseCochainCupProduct_hom_single h₀ h₁ h₂ hf₀ hf₁ hf₂ (i := 1)
    (j := 1) (n := 2) rfl a b p₂
  have ha₁ : (a.hom (Finsupp.single q₁ 1)).down = 1 :=
    down_apply_single_eq_one huniq₁ fun h' ↦ ha (ModuleCat.hom_ext h')
  have hb₁ : (b.hom (Finsupp.single q₂ 1)).down = 1 :=
    down_apply_single_eq_one huniq₂ fun h' ↦ hb (ModuleCat.hom_ext h')
  rw [Fintype.sum_eq_single q₁ fun q hq ↦ absurd (huniq₁ q) hq,
    Fintype.sum_eq_single q₂ fun q hq ↦ absurd (huniq₂ q) hq, ha₁, hb₁, hq₁, hq₂,
    morseYSlice_mpullback_shearDiffeomorph hX hXε hw, ncard_singleton, ← hcup] at hval
  erw [IsMorseSmale.morseCochainComplex_d_hom_hom_apply h₀ hf₀ 1 z,
    h₀.morseBoundaryAt_eq_zero_of_morseBoundary_eq_zero hf₀
      (h₀.morseBoundary_projectiveMomentFunction_real hf₀), LinearMap.zero_apply, map_zero,
    ULift.zero_down] at hval
  exact zero_ne_one hval

end Shear

namespace IsMorseSmaleTriple

variable {X : (x : ℙ ℝ (Fin 3 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x}

/-- **The square of the generator of `H¹(ℝℙ²; 𝔽₂)` is nonzero.** Let `X` be an adapted
pseudo-gradient of the moment function on `ℝℙ²` with increasing weights, commuting with the sign
changes, and `σ₁^* X`, `σ₋₁^* X` its pullbacks along the projective shears, which form a Morse–Smale
triple with `X` (`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleTriple_mpullback_shearDiffeomorph`).
Then the mod-two Morse cup product
`H¹(f ∘ σ₁, σ₁^* X) × H¹(f ∘ σ₋₁, σ₋₁^* X) → H²(f, X)` of two nonzero classes is nonzero. This
is the relation `x² ≠ 0` of the cohomology ring `𝔽₂[x] / (x³)` of `ℝℙ²`, computed by counting the
single Y-flow line from the maximum `[e₂]` of `f` to the saddles of the two leaves. -/
theorem morseCohomologyCupProduct_ne_zero_shearDiffeomorph {hX : IsAdaptedPseudoGradient
      (projectiveMomentFunction ℝ w) X} (hw : StrictMono w)
    (hXε : ∀ (ε : Fin 3 → ℤˣ) x,
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ε • ·) x (X x) = X (ε • x))
    (h : IsMorseSmaleTriple hX (hX.mpullback (shearDiffeomorph 1))
      (hX.mpullback (shearDiffeomorph (-1))))
    (h₀ : hX.IsMorseSmale) (h₁ : (hX.mpullback (shearDiffeomorph 1)).IsMorseSmale)
    (h₂ : (hX.mpullback (shearDiffeomorph (-1))).IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
    (hf₁ : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w ∘ shearDiffeomorph 1))
    (hf₂ : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w ∘ shearDiffeomorph (-1)))
    {x : (h₁.morseCochainComplex hf₁).homology 1} {y : (h₂.morseCochainComplex hf₂).homology 1}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    h.morseCohomologyCupProduct h₀ h₁ h₂ hf₀ hf₁ hf₂ 1 1 2 rfl x y ≠ 0 := by
  obtain ⟨a', rfl⟩ := (h₁.morseCochainComplex hf₁).moduleCat_homologyπ_surjective 1 x
  obtain ⟨b', rfl⟩ := (h₂.morseCochainComplex hf₂).moduleCat_homologyπ_surjective 1 y
  rw [morseCohomologyCupProduct_homologyπ]
  intro hzero
  -- A class of degree two vanishes only for a coboundary `δz = z ∘ ∂`.
  obtain ⟨z, hz⟩ := ((h₀.morseCochainComplex hf₀).moduleCat_homologyπ_eq_zero_iff (n := 2)
    (m := 1) (by simp) _).1 hzero
  have hcup := congrArg ((h₀.morseCochainComplex hf₀).iCycles 2) hz
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply] at hcup
  erw [CochainComplex.iCycles_moduleCatCyclesMap₂] at hcup
  -- The cocycles underlying the two nonzero classes are nonzero.
  refine morseCochainComplex_d_ne_morseCochainCupProduct hX hXε hw h₀ h₁ h₂ hf₀ hf₁ hf₂
    (fun ha ↦ hx ?_) (fun hb ↦ hy ?_) z hcup
  · rw [(h₁.morseCochainComplex hf₁).moduleCat_iCycles_injective 1 (ha.trans (map_zero _).symm),
      map_zero]
  · rw [(h₂.morseCochainComplex hf₂).moduleCat_iCycles_injective 1 (hb.trans (map_zero _).symm),
      map_zero]

end IsMorseSmaleTriple

end IsAdaptedPseudoGradient

end TauCeti
