/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import TauCeti.Basic.ENNReal.Real
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import TauCeti.Geometry.Symplectic.Manifold.Rescale
import TauCeti.Topology.SeparatedMap

/-!
# The `π₁`-sensitive Hofer–Zehnder capacity

Let `σ` be a smooth two-form on a manifold `M`, and let `U, W ⊆ M`. A function `F : M → ℝ` is
**`HZ°`-admissible for `U` in `W`** (`TauCeti.SmoothTwoForm.IsContractibleHZAdmissible`) when

* `F` is smooth, nonnegative, and its support is compact and contained in the interior of `U`
  and in the interior of the manifold `M`, and `F` vanishes on a nonempty open subset of `U`
  (`TauCeti.IsHZNormalized`, the normalisation shared with the relative capacity);
* `F` attains its maximum on a nonempty open set;
* the Hamiltonian vector field `X_F` (`TauCeti.SmoothTwoForm.hamiltonianVectorField`, which
  satisfies `ι_{X_F} σ = dF` when `σ` is nondegenerate and `M` is finite-dimensional) has no
  **fast periodic orbits contractible in `W`**: every integral curve `γ` of `X_F` that is
  `T`-periodic for some `0 < T ≤ 1`, and whose loop `ℝ/Tℤ → W` is contractible in `W`, is
  constant.

The **`π₁`-sensitive Hofer–Zehnder capacity** of `U` in `W` is

`c°_HZ(U; W) = sup {max F | F is HZ°-admissible for U in W} ∈ [0, ∞]`

(`TauCeti.SmoothTwoForm.contractibleHZCapacity σ W U`). For `U = W` this is the capacity
`c°_HZ(W)` of `W`, `TauCeti.SmoothTwoForm.contractibleHZCapacity σ W W`, in which contractibility
is tested in the support region itself. Only orbits that are contractible *in `W`* are excluded,
so `c°_HZ(U; W)` is at least the Hofer–Zehnder capacity of `U`, in which every fast periodic orbit
is excluded. A `T`-periodic orbit is also `kT`-periodic, so the condition concerns all iterates of
period at most `1`.

For a fixed ambient set `W` the capacity is monotone in `U`, and enlarging `W` only adds
contractible loops to be excluded, so it decreases in `W`: for `U ⊆ U'` and `W ⊆ W'`,
`c°_HZ(U; W') ≤ c°_HZ(U'; W)` (`TauCeti.SmoothTwoForm.contractibleHZCapacity_mono`). In particular
`c°_HZ(U; W) ≤ c°_HZ(W)` for `U ⊆ W`. The capacity `c°_HZ(W)` of a set, by contrast, is not
monotone under inclusions `W ⊆ W'`: a loop in `W` may be contractible in `W'` without being
contractible in `W`, so an admissible Hamiltonian for `W` need not be admissible for `W'`. In the
annulus `A = {1 < |z| < 2}` inside the disc `D = {|z| < 2}` of `ℝ²`, the nonconstant orbits of a
radial Hamiltonian supported in `A` wind around the hole, so none of them is contractible in `A`
and `c°_HZ(A) = ∞`, while `c°_HZ(A; D) ≤ c°_HZ(D)`, and `c°_HZ(D)` is the Hofer–Zehnder capacity
`4π` of the simply connected disc.

The definition makes sense for any two-form `σ`. When `σ` is nondegenerate and `M` is
finite-dimensional, the capacity is conformal, `c°_HZ(U; W, cσ) = c · c°_HZ(U; W, σ)` for `c > 0`
(`TauCeti.SmoothTwoForm.IsNondegenerate.contractibleHZCapacity_smul`), and invariant under
symplectomorphisms, `c°_HZ(ψ(U); ψ(W), σ₂) = c°_HZ(U; W, ψ^*σ₂)`
(`TauCeti.SmoothTwoForm.IsNondegenerate.contractibleHZCapacity_image`). The conformality rests on
`X^{cσ}_{cF} = X^σ_F` (`TauCeti.SmoothTwoForm.IsNondegenerate.hamiltonianVectorField_smul_smul`),
so that `cF` is admissible for `cσ` exactly when `F` is admissible for `σ`.

The invariance is the case of diffeomorphisms of a more general pullback. Let `ψ : M → M₂` be a
smooth local diffeomorphism pulling a nondegenerate form `σ₂` back to `σ`, which is surjective and
under which preimages of compact sets lie in compact sets (`Tendsto ψ (cocompact M) (cocompact M₂)`,
as for a finite covering). Then a Hamiltonian `G` admissible for `U` in `W` pulls back to `G ∘ ψ`,
admissible for `ψ⁻¹(U)` in `ψ⁻¹(W)` with the same maximum
(`TauCeti.SmoothTwoForm.IsContractibleHZAdmissible.comp`), so that
`c°_HZ(U; W, σ₂) ≤ c°_HZ(ψ⁻¹(U); ψ⁻¹(W), σ)`
(`TauCeti.SmoothTwoForm.IsNondegenerate.le_contractibleHZCapacity_preimage`). The support, sign,
vanishing and maximum conditions pass to `G ∘ ψ` because `ψ` is continuous, surjective and
cocompact, and because a local diffeomorphism sends boundary points of `M` exactly to boundary
points of `M₂`. For the periodic orbits, the naturality of Hamiltonian vector fields shows that
`ψ` carries a fast periodic orbit `γ` of `G ∘ ψ`, contractible in `ψ⁻¹(W)`, to a fast periodic
orbit `ψ ∘ γ` of `G`, contractible in `W`. The latter is constant, so `γ` runs in one fibre of
`ψ`; the fibres of a local homeomorphism are discrete, so `γ` is constant as well. Pulling back
along `ψ` and along `ψ⁻¹` gives the invariance under symplectomorphisms.

Finiteness of `c°_HZ(U; W)` is the hypothesis under which the Hofer–Zehnder–Struwe monotonicity
argument produces closed characteristics, contractible in `W`, on almost every level of a family
of hypersurfaces in `U`, and upper bounds for it are what Floer-theoretic spectral invariants of
cotangent bundles provide.

## Main definitions

* `TauCeti.IsHZNormalized`: the support, sign and vanishing normalisation of the Hamiltonians in
  Hofer–Zehnder-type capacities.
* `TauCeti.SmoothTwoForm.IsContractibleHZAdmissible`: the admissible Hamiltonians.
* `TauCeti.SmoothTwoForm.contractibleHZCapacity`: the `π₁`-sensitive Hofer–Zehnder capacity.

## Main results

* `TauCeti.SmoothTwoForm.contractibleHZCapacity_mono`: monotonicity in the set, and
  antitonicity in the set in which contractibility is tested.
* `TauCeti.SmoothTwoForm.IsNondegenerate.isContractibleHZAdmissible_smul_smul_iff`: `cF` is
  admissible for `cσ` exactly when `F` is admissible for `σ`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.contractibleHZCapacity_smul`: conformality.
* `TauCeti.SmoothTwoForm.IsContractibleHZAdmissible.comp`: admissible Hamiltonians pull back
  along surjective cocompact local symplectomorphisms (`TauCeti.IsHZNormalized.comp` for the
  normalisation).
* `TauCeti.SmoothTwoForm.IsNondegenerate.le_contractibleHZCapacity_preimage`: capacities do not
  decrease under pullback along such maps.
* `TauCeti.SmoothTwoForm.IsNondegenerate.contractibleHZCapacity_image`: invariance under
  symplectomorphisms.

## References

* H. Hofer, E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994,
  Sections 3.1 and 4.1.
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 12.3.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Definition 6.1 and the remarks
  following it.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff ENNReal Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {W : Set M} {F : M → ℝ}

variable (I) in
/-- A function `F` on a manifold is **Hofer–Zehnder normalised** for a subset `W` when it is
smooth and nonnegative, its support is compact and lies in the interiors of `W` and of `M`, and it
vanishes on a nonempty open subset of `W` (Hofer–Zehnder §4.1). These are the conditions, other
than those on its maximum and on its periodic orbits, under which a Hamiltonian enters the
`π₁`-sensitive Hofer–Zehnder capacities. On a closed manifold with `W = M` the support conditions
are vacuous, and the vanishing condition is what excludes positive constants. -/
structure IsHZNormalized (W : Set M) (F : M → ℝ) : Prop where
  /-- A normalised Hamiltonian is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ F
  /-- A normalised Hamiltonian has compact support. -/
  isCompact_tsupport : IsCompact (tsupport F)
  /-- A normalised Hamiltonian is supported in the interior of `W`. -/
  tsupport_subset_interior : tsupport F ⊆ interior W
  /-- A normalised Hamiltonian is supported away from the boundary of the manifold. -/
  tsupport_subset_interior_manifold : tsupport F ⊆ I.interior M
  /-- A normalised Hamiltonian is nonnegative. -/
  nonneg : ∀ x, 0 ≤ F x
  /-- A normalised Hamiltonian vanishes on a nonempty open subset of `W`. -/
  exists_isOpen_eqOn_zero : ∃ U : Set M, IsOpen U ∧ U.Nonempty ∧ U ⊆ W ∧ EqOn F 0 U

/-- A Hamiltonian normalised for `W` is normalised for every `W' ⊇ W`. -/
theorem IsHZNormalized.mono {W' : Set M} (hW : W ⊆ W') (hF : IsHZNormalized I W F) :
    IsHZNormalized I W' F where
  contMDiff := hF.contMDiff
  isCompact_tsupport := hF.isCompact_tsupport
  tsupport_subset_interior := hF.tsupport_subset_interior.trans (interior_mono hW)
  tsupport_subset_interior_manifold := hF.tsupport_subset_interior_manifold
  nonneg := hF.nonneg
  exists_isOpen_eqOn_zero := by
    obtain ⟨U, hU, hUne, hUW, hzero⟩ := hF.exists_isOpen_eqOn_zero
    exact ⟨U, hU, hUne, hUW.trans hW, hzero⟩

/-- A nonnegative multiple of a normalised Hamiltonian is normalised. -/
theorem IsHZNormalized.smul {c : ℝ} (hc : 0 ≤ c) (hF : IsHZNormalized I W F) :
    IsHZNormalized I W (c • F) where
  contMDiff := (contDiff_const_smul c).comp_contMDiff hF.contMDiff
  isCompact_tsupport := hF.isCompact_tsupport.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_smul_subset_right (fun _ ↦ c) F)
  tsupport_subset_interior :=
    (tsupport_smul_subset_right (fun _ ↦ c) F).trans hF.tsupport_subset_interior
  tsupport_subset_interior_manifold :=
    (tsupport_smul_subset_right (fun _ ↦ c) F).trans hF.tsupport_subset_interior_manifold
  nonneg x := mul_nonneg hc (hF.nonneg x)
  exists_isOpen_eqOn_zero := by
    obtain ⟨U, hU, hUne, hUW, hzero⟩ := hF.exists_isOpen_eqOn_zero
    exact ⟨U, hU, hUne, hUW, fun x hx ↦ by simp [hzero hx]⟩

section Transport

variable {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

/-- **Normalised Hamiltonians pull back along surjective cocompact local diffeomorphisms.** If
`ψ : M → M₂` is a smooth local diffeomorphism which is surjective and under which preimages of
compact sets lie in compact sets, and `G` is normalised for `U`, then `G ∘ ψ` is normalised for
`ψ⁻¹(U)`. -/
theorem IsHZNormalized.comp {ψ : M → M₂} {U : Set M₂} {G : M₂ → ℝ}
    (hψ : IsLocalDiffeomorph I I₂ ∞ ψ) (hcpt : Tendsto ψ (cocompact M) (cocompact M₂))
    (hsurj : Function.Surjective ψ) (hG : IsHZNormalized I₂ U G) :
    IsHZNormalized I (ψ ⁻¹' U) (G ∘ ψ) where
  contMDiff := hG.contMDiff.comp hψ.contMDiff
  isCompact_tsupport := by
    -- `tsupport (G ∘ ψ)` is closed and lies in `ψ⁻¹(tsupport G)`, which lies in a compact set.
    obtain ⟨K, hK, hsub⟩ := mem_cocompact'.1
      (hcpt hG.isCompact_tsupport.compl_mem_cocompact)
    refine hK.of_isClosed_subset (isClosed_tsupport _)
      ((tsupport_comp_subset_preimage G hψ.contMDiff.continuous).trans ?_)
    simpa using hsub
  tsupport_subset_interior := (tsupport_comp_subset_preimage G hψ.contMDiff.continuous).trans <|
    (preimage_mono hG.tsupport_subset_interior).trans
      (preimage_interior_subset_interior_preimage hψ.contMDiff.continuous)
  tsupport_subset_interior_manifold :=
    (tsupport_comp_subset_preimage G hψ.contMDiff.continuous).trans fun x hx ↦
      ((hψ x).isInteriorPoint_iff (by simp)).2 (hG.tsupport_subset_interior_manifold hx)
  nonneg x := hG.nonneg (ψ x)
  exists_isOpen_eqOn_zero := by
    obtain ⟨O, hO, hOne, hOU, hzero⟩ := hG.exists_isOpen_eqOn_zero
    exact ⟨ψ ⁻¹' O, hO.preimage hψ.contMDiff.continuous, hOne.preimage hsurj, preimage_mono hOU,
      fun x hx ↦ hzero hx⟩

/-- A diffeomorphism `ψ` carries a Hamiltonian `F` normalised for `W` to the Hamiltonian
`F ∘ ψ⁻¹` normalised for `ψ(W)`. -/
theorem IsHZNormalized.comp_symm (ψ : M ≃ₘ⟮I, I₂⟯ M₂) (hF : IsHZNormalized I W F) :
    IsHZNormalized I₂ (ψ '' W) (F ∘ ψ.symm) := by
  rw [ψ.image_eq_preimage_symm]
  exact hF.comp ψ.symm.isLocalDiffeomorph ψ.symm.toHomeomorph.map_cocompact.le ψ.symm.surjective

end Transport

namespace SmoothTwoForm

variable [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {U : Set M}

/-- A function `F` is **`HZ°`-admissible for `U` in `W`**, for subsets `U` and `W` of a manifold
with two-form `σ`, when it is smooth and nonnegative, its support is compact and lies in the
interiors of `U` and of `M`, it vanishes on a nonempty open subset of `U` (that is, it is
normalised for `U`, `TauCeti.IsHZNormalized`), it attains its maximum on a nonempty open set, and
its Hamiltonian vector field has no nonconstant `T`-periodic orbit with `0 < T ≤ 1` whose loop is
contractible in `W`. These are the Hamiltonians whose maxima define the `π₁`-sensitive
Hofer–Zehnder capacity `c°_HZ(U; W)`; for `U = W` they define the capacity `c°_HZ(W)`. -/
structure IsContractibleHZAdmissible (σ : SmoothTwoForm I M) (W U : Set M) (F : M → ℝ) : Prop
    extends IsHZNormalized I U F where
  /-- An admissible Hamiltonian attains its maximum on a nonempty open set. -/
  exists_isOpen_isMaxOn : ∃ O : Set M, IsOpen O ∧ O.Nonempty ∧ ∀ x ∈ O, IsMaxOn F univ x
  /-- **No fast periodic orbits contractible in `W`.** A `T`-periodic orbit of the Hamiltonian
  vector field with `0 < T ≤ 1`, whose loop `ℝ/Tℤ → W` is contractible in `W`, is constant. -/
  eq_of_isMIntegralCurve : ∀ (T : ℝ) (γ : ℝ → M), 0 < T → T ≤ 1 →
    IsMIntegralCurve γ (σ.hamiltonianVectorField F) → Function.Periodic γ T →
    (∃ g : C(AddCircle T, W), g.Nullhomotopic ∧ ∀ t : ℝ, (g t : M) = γ t) → ∀ t, γ t = γ 0

/-- **Admissibility is monotone.** A Hamiltonian `HZ°`-admissible for `U` in `W` is
`HZ°`-admissible for `U'` in `W'` whenever `U ⊆ U'` and `W' ⊆ W`: a loop contractible in `W'` is
contractible in `W`. -/
theorem IsContractibleHZAdmissible.mono {W' U' : Set M} (hW : W' ⊆ W) (hU : U ⊆ U')
    (hF : σ.IsContractibleHZAdmissible W U F) : σ.IsContractibleHZAdmissible W' U' F where
  toIsHZNormalized := hF.toIsHZNormalized.mono hU
  exists_isOpen_isMaxOn := hF.exists_isOpen_isMaxOn
  eq_of_isMIntegralCurve T γ hT hT1 hγ hper := fun ⟨g, hg, hgγ⟩ ↦
    hF.eq_of_isMIntegralCurve T γ hT hT1 hγ hper
      ⟨(ContinuousMap.inclusion hW).comp g, hg.comp_right _, hgγ⟩

variable (σ W U) in
/-- The **`π₁`-sensitive Hofer–Zehnder capacity** `c°_HZ(U; W)` of a subset `U` in a subset `W` of
a manifold with a two-form `σ`: the supremum, in `[0, ∞]`, of the maxima of the Hamiltonians
`HZ°`-admissible for `U` in `W` (`TauCeti.SmoothTwoForm.IsContractibleHZAdmissible`). For
`U = W`, `σ.contractibleHZCapacity W W` is the capacity `c°_HZ(W)` of `W`. -/
def contractibleHZCapacity : ℝ≥0∞ :=
  ⨆ (F : M → ℝ) (_ : σ.IsContractibleHZAdmissible W U F), ENNReal.ofReal (⨆ x, F x)

variable (σ W U) in
/-- The defining supremum of the `π₁`-sensitive Hofer–Zehnder capacity. -/
theorem contractibleHZCapacity_def :
    σ.contractibleHZCapacity W U =
      ⨆ (F : M → ℝ) (_ : σ.IsContractibleHZAdmissible W U F), ENNReal.ofReal (⨆ x, F x) :=
  (rfl)

/-- The maximum of an admissible Hamiltonian is a lower bound for the capacity. -/
theorem IsContractibleHZAdmissible.ofReal_iSup_le_contractibleHZCapacity
    (hF : σ.IsContractibleHZAdmissible W U F) :
    ENNReal.ofReal (⨆ x, F x) ≤ σ.contractibleHZCapacity W U :=
  le_iSup₂ (f := fun F (_ : σ.IsContractibleHZAdmissible W U F) ↦ ENNReal.ofReal (⨆ x, F x)) F hF

/-- The capacity is at most `a` exactly when the maximum of every admissible Hamiltonian is. -/
theorem contractibleHZCapacity_le_iff {a : ℝ≥0∞} :
    σ.contractibleHZCapacity W U ≤ a ↔
      ∀ F, σ.IsContractibleHZAdmissible W U F → ENNReal.ofReal (⨆ x, F x) ≤ a :=
  iSup₂_le_iff

/-- **Monotonicity of the capacity.** If `W ⊆ W'` and `U ⊆ U'`, then `c°_HZ(U; W')` is at most
`c°_HZ(U'; W)`: enlarging the set in which contractibility is tested excludes more orbits, while
enlarging the support region admits more Hamiltonians. In particular `c°_HZ(U; W) ≤ c°_HZ(W)` for
`U ⊆ W`. -/
theorem contractibleHZCapacity_mono {W' U' : Set M} (hW : W ⊆ W') (hU : U ⊆ U') :
    σ.contractibleHZCapacity W' U ≤ σ.contractibleHZCapacity W U' :=
  contractibleHZCapacity_le_iff.2 fun _ hF ↦
    (hF.mono hW hU).ofReal_iSup_le_contractibleHZCapacity

/-! ### Conformality -/

section Conformality

variable [FiniteDimensional ℝ E]

/-- Rescaling the form and an admissible Hamiltonian by the same `c > 0` gives an admissible
Hamiltonian. -/
private theorem IsContractibleHZAdmissible.smul_smul (hσ : σ.IsNondegenerate) {c : ℝ}
    (hc : 0 < c) (hF : σ.IsContractibleHZAdmissible W U F) :
    (c • σ).IsContractibleHZAdmissible W U (c • F) where
  toIsHZNormalized := hF.toIsHZNormalized.smul hc.le
  exists_isOpen_isMaxOn := by
    obtain ⟨U, hU, hUne, hmax⟩ := hF.exists_isOpen_isMaxOn
    exact ⟨U, hU, hUne, fun x hx ↦ isMaxOn_iff.2 fun y hy ↦
      mul_le_mul_of_nonneg_left (isMaxOn_iff.1 (hmax x hx) y hy) hc.le⟩
  eq_of_isMIntegralCurve := by
    rw [hσ.hamiltonianVectorField_smul_smul hc.ne']
    exact hF.eq_of_isMIntegralCurve

/-- **Admissibility is conformal.** For a nondegenerate form `σ` and `c > 0`, `cF` is admissible
for `cσ` exactly when `F` is admissible for `σ`. -/
theorem IsNondegenerate.isContractibleHZAdmissible_smul_smul_iff (hσ : σ.IsNondegenerate)
    {c : ℝ} (hc : 0 < c) :
    (c • σ).IsContractibleHZAdmissible W U (c • F) ↔ σ.IsContractibleHZAdmissible W U F := by
  refine ⟨fun h ↦ ?_, IsContractibleHZAdmissible.smul_smul hσ hc⟩
  have h' := IsContractibleHZAdmissible.smul_smul (hσ.smul c hc.ne') (inv_pos.2 hc) h
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, one_smul] at h'

/-- **Conformality of the capacity.** For a nondegenerate form `σ` and `c > 0`,
`c°_HZ(U; W, cσ) = c · c°_HZ(U; W, σ)`. -/
theorem IsNondegenerate.contractibleHZCapacity_smul (hσ : σ.IsNondegenerate) {c : ℝ} (hc : 0 < c)
    (W U : Set M) :
    (c • σ).contractibleHZCapacity W U = ENNReal.ofReal c * σ.contractibleHZCapacity W U :=
  iSup₂_ofReal_iSup_eq_ofReal_mul hc fun _ ↦ hσ.isContractibleHZAdmissible_smul_smul_iff hc

end Conformality

/-! ### Invariance under symplectomorphisms -/

section Invariance

variable {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₂] {σ₂ : SmoothTwoForm I₂ M₂}

omit [FiniteDimensional ℝ E₂] in
/-- **Admissible Hamiltonians pull back along surjective cocompact local symplectomorphisms.** Let
`ψ : M → M₂` be a smooth local diffeomorphism pulling a nondegenerate form `σ₂` back to `σ`, which
is surjective and under which preimages of compact sets lie in compact sets. If `G` is
`HZ°`-admissible for `U₂` in `W₂`, then `G ∘ ψ` is `HZ°`-admissible for `ψ⁻¹(U₂)` in
`ψ⁻¹(W₂)`. -/
theorem IsContractibleHZAdmissible.comp {ψ : M → M₂} {W₂ U₂ : Set M₂} {G : M₂ → ℝ}
    (hσ₂ : σ₂.IsNondegenerate) (hψ : IsLocalDiffeomorph I I₂ ∞ ψ)
    (hψσ : SmoothForm.mpullback ψ hψ.contMDiff σ₂ = σ)
    (hcpt : Tendsto ψ (cocompact M) (cocompact M₂)) (hsurj : Function.Surjective ψ)
    (hG : σ₂.IsContractibleHZAdmissible W₂ U₂ G) :
    σ.IsContractibleHZAdmissible (ψ ⁻¹' W₂) (ψ ⁻¹' U₂) (G ∘ ψ) := by
  refine
    { toIsHZNormalized := hG.toIsHZNormalized.comp hψ hcpt hsurj
      exists_isOpen_isMaxOn := ?_
      eq_of_isMIntegralCurve := ?_ }
  · obtain ⟨O, hO, hOne, hmax⟩ := hG.exists_isOpen_isMaxOn
    exact ⟨ψ ⁻¹' O, hO.preimage hψ.contMDiff.continuous, hOne.preimage hsurj,
      fun x hx ↦ isMaxOn_iff.2 fun y _ ↦ isMaxOn_iff.1 (hmax _ hx) (ψ y) (mem_univ _)⟩
  · rintro T γ hT hT1 hγ hper ⟨g, hg, hgγ⟩ t
    -- `M₂` is nonempty, and its model space is finite-dimensional, being isomorphic to `E`.
    obtain ⟨-, -, ⟨y, -⟩, -⟩ := hG.exists_isOpen_eqOn_zero
    obtain ⟨x, -⟩ := hsurj y
    obtain ⟨d, -⟩ := hψ.isInvertible_mfderiv (by simp) x
    have : FiniteDimensional ℝ E₂ := d.toLinearEquiv.finiteDimensional
    have hσ : σ.IsNondegenerate := hψσ ▸ hσ₂.isNondegenerate_mpullback_of_isLocalDiffeomorph hψ
    -- The projected curve `ψ ∘ γ` is a fast periodic orbit of `G`, contractible in `W₂`.
    have hγ₂ : IsMIntegralCurve (ψ ∘ γ) (σ₂.hamiltonianVectorField G) :=
      hσ.isMIntegralCurve_comp_hamiltonianVectorField hσ₂ hψ.contMDiff hψσ
        (fun _ ↦ (hψ.isInvertible_mfderiv (by simp) _).surjective)
        (fun _ ↦ (hG.contMDiff _).mdifferentiableAt (by simp)) hγ
    let r : C(ψ ⁻¹' W₂, W₂) :=
      ⟨fun z ↦ ⟨ψ z, z.property⟩, (hψ.contMDiff.continuous.comp continuous_subtypeVal).subtype_mk _⟩
    have hconst := hG.eq_of_isMIntegralCurve T (ψ ∘ γ) hT hT1 hγ₂ (hper.comp ψ)
      ⟨r.comp g, hg.comp_right _, fun s ↦ by simp [r, hgγ]⟩
    -- So `γ` runs in the fibre of `ψ` through `γ 0`, which is discrete.
    have := (hψ.isLocalHomeomorph.isLocallyInjective.isDiscrete_preimage_singleton
      (ψ (γ 0))).to_subtype
    let γ' : ℝ → ψ ⁻¹' {ψ (γ 0)} := fun s ↦ ⟨γ s, hconst s⟩
    exact congrArg Subtype.val
      ((hγ.continuous.subtype_mk _ : Continuous γ').isConst_of_preconnectedSpace t 0)

omit [FiniteDimensional ℝ E] in
/-- A symplectomorphism `ψ` carries a Hamiltonian `F` admissible for `U` in `W` to the
Hamiltonian `F ∘ ψ⁻¹` admissible for `ψ(U)` in `ψ(W)`. -/
theorem IsContractibleHZAdmissible.comp_symm (hσ₂ : σ₂.IsNondegenerate)
    (ψ : M ≃ₘ⟮I, I₂⟯ M₂) (hψ : SmoothForm.mpullback ψ ψ.contMDiff σ₂ = σ)
    (hF : σ.IsContractibleHZAdmissible W U F) :
    σ₂.IsContractibleHZAdmissible (ψ '' W) (ψ '' U) (F ∘ ψ.symm) := by
  have hσ : σ.IsNondegenerate := hψ ▸ hσ₂.isNondegenerate_mpullback_of_isLocalDiffeomorph
    ψ.isLocalDiffeomorph
  rw [ψ.image_eq_preimage_symm, ψ.image_eq_preimage_symm]
  exact hF.comp hσ ψ.symm.isLocalDiffeomorph (SmoothForm.mpullback_symm_eq_of_mpullback_eq hψ)
    ψ.symm.toHomeomorph.map_cocompact.le ψ.symm.surjective

omit [FiniteDimensional ℝ E₂] in
/-- **Capacities do not decrease under pullback along surjective cocompact local
symplectomorphisms.** Let `ψ : M → M₂` be a smooth local diffeomorphism pulling a nondegenerate
form `σ₂` back to `σ`, which is surjective and under which preimages of compact sets lie in
compact sets, as for a finite covering. Then `c°_HZ(U; W, σ₂) ≤ c°_HZ(ψ⁻¹(U); ψ⁻¹(W), σ)` for all
`U, W ⊆ M₂`. -/
theorem IsNondegenerate.le_contractibleHZCapacity_preimage {ψ : M → M₂}
    (hσ₂ : σ₂.IsNondegenerate) (hψ : IsLocalDiffeomorph I I₂ ∞ ψ)
    (hψσ : SmoothForm.mpullback ψ hψ.contMDiff σ₂ = σ)
    (hcpt : Tendsto ψ (cocompact M) (cocompact M₂)) (hsurj : Function.Surjective ψ)
    (W U : Set M₂) :
    σ₂.contractibleHZCapacity W U ≤ σ.contractibleHZCapacity (ψ ⁻¹' W) (ψ ⁻¹' U) :=
  contractibleHZCapacity_le_iff.2 fun G hG ↦ by
    simpa only [Function.comp_apply, hsurj.iSup_comp] using
      (hG.comp hσ₂ hψ hψσ hcpt hsurj).ofReal_iSup_le_contractibleHZCapacity

/-- **Symplectic invariance of the capacity.** If a diffeomorphism `ψ : M → M₂` pulls a
nondegenerate form `σ₂` back to `σ`, then `c°_HZ(ψ(U); ψ(W), σ₂) = c°_HZ(U; W, σ)` for all
`U, W ⊆ M`. -/
theorem IsNondegenerate.contractibleHZCapacity_image (hσ₂ : σ₂.IsNondegenerate)
    (ψ : M ≃ₘ⟮I, I₂⟯ M₂) (hψ : SmoothForm.mpullback ψ ψ.contMDiff σ₂ = σ) (W U : Set M) :
    σ₂.contractibleHZCapacity (ψ '' W) (ψ '' U) = σ.contractibleHZCapacity W U := by
  have hσ : σ.IsNondegenerate := hψ ▸ hσ₂.isNondegenerate_mpullback_of_isLocalDiffeomorph
    ψ.isLocalDiffeomorph
  -- Pull back along `ψ` for one inequality and along `ψ⁻¹` for the other.
  refine le_antisymm ?_ ?_
  · convert hσ₂.le_contractibleHZCapacity_preimage ψ.isLocalDiffeomorph hψ
      ψ.toHomeomorph.map_cocompact.le ψ.surjective (ψ '' W) (ψ '' U) using 2 <;>
    exact (ψ.injective.preimage_image _).symm
  · rw [ψ.image_eq_preimage_symm, ψ.image_eq_preimage_symm]
    exact hσ.le_contractibleHZCapacity_preimage ψ.symm.isLocalDiffeomorph
      (SmoothForm.mpullback_symm_eq_of_mpullback_eq hψ) ψ.symm.toHomeomorph.map_cocompact.le
      ψ.symm.surjective W U

end Invariance

end SmoothTwoForm

end TauCeti
