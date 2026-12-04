/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CanonicalSpinor
public import TauCeti.Analysis.PDE.SeibergWitten.Canonical.Line
public import TauCeti.Geometry.Symplectic.Complex.ZeroOneCovector
public import TauCeti.Topology.VectorBundle.Complex.Structure
import TauCeti.Geometry.Symplectic.Complex.AntilinearPart

/-!
# The negative half-spinors of the canonical `Spinᶜ` structure

Let `E → X` be a rank-four real vector bundle with fibre inner products and a continuous fibrewise
orthogonal complex structure `J`, such as the tangent bundle of an almost Hermitian four-manifold,
and let `𝔰` be its canonical `Spinᶜ` structure
(`TauCeti.OrthonormalFrameBundle.canonicalSpinCStructure`), with canonical spinor `u₀`
(`TauCeti.OrthonormalFrameBundle.canonicalSpinor`), a section of the positive half-spinor bundle
`W⁺` on the `-2i`-eigenline of `c₂(ω)`. This file identifies the negative half-spinor bundle
`W⁻ = 𝔰.halfSpinorBundle o hQ b ρ hρ (-1)` with `E`, regarded as a complex vector bundle through
`J`, by Clifford multiplication on `u₀`:

`(E, J) ≃ W⁻`,  `v ↦ c(v) u₀`.

This is the Clifford intertwiner of the identification `W⁻ = Λ^(0,1)` of the canonical `Spinᶜ`
structure of an almost Hermitian four-manifold, `(E, J)` being isomorphic to its `(0,1)`-covectors
through the metric. In Taubes's analysis of the Seiberg–Witten equations on a symplectic
four-manifold it is the identification through which the Dirac operator on `α u₀ + β` is read as
`√2 ∂bar_a α` plus a term in `β`.

**Complex linearity.** A unitary frame `p` carries `J` to the model complex structure `JV`
(`TauCeti.OrthonormalFrameBundle.vectorFrame_canonicalSpinCStructureInl_apply_apply`), and on the
canonical line of the model, Clifford multiplication turns `JV` into `i`
(`TauCeti.SeibergWitten.ι_apply_apply_of_cliffordProjection_apply_eq_self`). Hence
`c(J v) u₀ = i c(v) u₀` on every fibre
(`TauCeti.OrthonormalFrameBundle.cliffordMul_apply_apply_canonicalSpinor`), so `v ↦ c(v) u₀` is
complex linear for the complex structure `J` of `E`. It is moreover Hermitian up to the factor
`‖u‖²`: `⟪c(v) u₀, c(w) u₀⟫ = (⟪v, w⟫ - i ⟪v, J w⟫) ‖u‖²`
(`TauCeti.OrthonormalFrameBundle.inner_cliffordMul_canonicalSpinor`).

**The isomorphism.** When the model positive half-spinors have complex dimension two and `u ≠ 0`,
Clifford multiplication by the model spinor `u` is a real isomorphism from the model four-space
onto the model negative half-spinors (`CliffordAlgebra.cliffordMulEquiv`). Read in a unitary
frame, `v ↦ c(v) u₀` is therefore bijective on every fibre, and it is a complex linear isomorphism
`(E x, J x) ≃ W⁻_x` (`TauCeti.OrthonormalFrameBundle.canonicalNegativeHalfSpinorEquiv`). In a
local unitary frame its coordinates are those of `v` in the frame, so it is continuous on total
spaces (`TauCeti.OrthonormalFrameBundle.continuous_cliffordMul_canonicalSpinor`,
`TauCeti.OrthonormalFrameBundle.continuous_canonicalNegativeHalfSpinorEquiv`).

**The `(0,1)`-covectors.** Composed with the metric isomorphism `v ↦ v♭ = ⟪v, ·⟫ - i ⟪J v, ·⟫` of
`(E x, J x)` with its `(0,1)`-covectors (`TauCeti.AlmostComplexStructure.zeroOneFlatEquiv`), the
inverse of this isomorphism identifies `W⁻_x` with `Λ^(0,1)_x`, sending `c(v) u₀(x)` to `v♭`
(`TauCeti.OrthonormalFrameBundle.canonicalNegativeHalfSpinorZeroOneEquiv`). It is Hermitian up to
the factor `‖u‖² / 2`: in every orthonormal basis `f` of `E x`,
`2 ⟪c(v) u₀, c(w) u₀⟫ = (∑ᵢ conj (v♭ fᵢ) w♭ fᵢ) ‖u‖²`
(`TauCeti.OrthonormalFrameBundle.two_mul_inner_cliffordMul_canonicalSpinor`), so for a unit `u` it
is `√2` times an isometry for the Hilbert–Schmidt norm of covectors. On the model space, for a
real-linear `L` and a spinor `u₀` on the canonical line, the pointwise symbol `∑ᵢ L(bᵢ) c(bᵢ) u₀`
is `c(v) u₀` with `v♭ = 2 ∂bar L`
(`TauCeti.SeibergWitten.sum_smul_ι_apply_eq_ι_apply_of_zeroOneFlat_apply_eq`); `2 ∂bar` becomes
Taubes's `√2 ∂bar` for the isometric normalization.

**The Dirac symbol on the canonical spinor.** The same holds on every fibre. Let `L : E x → ℂ` be
real-linear, such as the covariant derivative `∇_a α` of a function `α` at `x`, and `f` an
orthonormal basis of `E x`. Since `v ↦ c(v) u₀` is complex linear, the Dirac symbol of `α u₀`,
`∑ᵢ L(fᵢ) c(fᵢ) u₀`, is `c(v) u₀` for the vector `v` with `v♭ = 2 ∂bar L`
(`TauCeti.OrthonormalFrameBundle.sum_smul_cliffordMul_canonicalSpinor_eq_cliffordMul`), so under
`W⁻_x ≃ Λ^(0,1)_x` it is the `(0,1)`-covector `2 ∂bar L : w ↦ L w + i L (J w)`
(`coe_canonicalNegativeHalfSpinorZeroOneEquiv_sum_smul_cliffordMul_apply`). Consequently its
norm is `2 ‖∂bar L‖ ‖u‖`
(`TauCeti.OrthonormalFrameBundle.norm_sum_smul_cliffordMul_canonicalSpinor`), it vanishes exactly
when `L` is complex linear, `L (J w) = i L w`
(`TauCeti.OrthonormalFrameBundle.sum_smul_cliffordMul_canonicalSpinor_eq_zero_iff`), and a Dirac
equation `∑ᵢ c(fᵢ) (L(fᵢ) u₀ + wᵢ) = 0` gives `2 ‖∂bar L‖ ‖u‖ = ‖∑ᵢ c(fᵢ) wᵢ‖`, which for
`u ≠ 0` determines `‖∂bar L‖` from the remaining terms
(`two_mul_norm_mul_norm_eq_norm_sum_cliffordMul_of_sum_cliffordMul_eq_zero`); the declarations
cited here without a namespace are in `TauCeti.OrthonormalFrameBundle`. These are statements at
one point, with the derivatives taken as data; the Dirac operator of a connection and `∂bar_a α`
as a differential operator are not constructed here.

## Main definitions

* `TauCeti.OrthonormalFrameBundle.canonicalNegativeHalfSpinorEquiv`: the complex linear
  isomorphism `(E x, J x) ≃ W⁻_x`, `v ↦ c(v) u₀(x)`.
* `TauCeti.OrthonormalFrameBundle.canonicalNegativeHalfSpinorZeroOneEquiv`: the complex linear
  isomorphism `W⁻_x ≃ Λ^(0,1)_x`, `c(v) u₀(x) ↦ v♭`.

## Main results

* `TauCeti.OrthonormalFrameBundle.cliffordMul_canonicalSpinor_eq_mk`:
  `c(v) u₀(x) = [[p, 1], c(κ_p v) u]` for every unitary frame `p` over `x`.
* `TauCeti.OrthonormalFrameBundle.cliffordMul_apply_apply_canonicalSpinor`:
  `c(J v) u₀ = i c(v) u₀`.
* `TauCeti.OrthonormalFrameBundle.inner_cliffordMul_canonicalSpinor`:
  `⟪c(v) u₀, c(w) u₀⟫ = (⟪v, w⟫ - i ⟪v, J w⟫) ‖u‖²`.
* `TauCeti.OrthonormalFrameBundle.continuous_cliffordMul_canonicalSpinor`,
  `TauCeti.OrthonormalFrameBundle.continuous_canonicalNegativeHalfSpinorEquiv`: continuity on total
  spaces.
* `TauCeti.OrthonormalFrameBundle.two_mul_inner_cliffordMul_canonicalSpinor`:
  `2 ⟪c(v) u₀, c(w) u₀⟫ = (∑ᵢ conj (v♭ fᵢ) w♭ fᵢ) ‖u‖²`.
* `TauCeti.OrthonormalFrameBundle.sum_smul_cliffordMul_canonicalSpinor_eq_cliffordMul`:
  `∑ᵢ L(fᵢ) c(fᵢ) u₀ = c(v) u₀` when `v♭ = 2 ∂bar L`.
* `coe_canonicalNegativeHalfSpinorZeroOneEquiv_sum_smul_cliffordMul_apply`: under
  `W⁻ ≃ Λ^(0,1)` the Dirac symbol `∑ᵢ L(fᵢ) c(fᵢ) u₀` is `2 ∂bar L`.
* `TauCeti.OrthonormalFrameBundle.norm_sum_smul_cliffordMul_canonicalSpinor`:
  `‖∑ᵢ L(fᵢ) c(fᵢ) u₀‖ = 2 ‖∂bar L‖ ‖u‖`.
* `TauCeti.OrthonormalFrameBundle.sum_smul_cliffordMul_canonicalSpinor_eq_zero_iff`: the symbol
  vanishes exactly when `L` is complex linear.
* `two_mul_norm_mul_norm_eq_norm_sum_cliffordMul_of_sum_cliffordMul_eq_zero`: the Dirac
  equation on `α u₀ + β` gives `2 ‖∂bar L‖ ‖u‖ = ‖∑ᵢ c(fᵢ) wᵢ‖`.

The two entries cited without a namespace are in `TauCeti.OrthonormalFrameBundle`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Appendix D.
* C. Okonek and A. Teleman, *Seiberg–Witten invariants and the Van de Ven conjecture*, 1995, §5.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.4.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d).
-/

public section

noncomputable section

open Bundle MulOpposite Module Module.End TauCeti CliffordAlgebra TauCeti.CliffordAlgebra
open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)

namespace TauCeti.OrthonormalFrameBundle

open Orientation.HalfSpinModel SeibergWitten

local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

variable {X : Type} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] {J : ∀ x, E x ≃ₗᵢ[ℝ] E x}
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E))
  (hJ₂ : ∀ x v, J x (J x v) = -v)
  (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
  (hF : finrank ℝ F = 4) (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
  (h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1)
  (h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (b : OrthonormalBasis (Fin 4) ℝ V)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance finiteDimensionalNegativeHalfSpinorModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

variable {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
  {u : o.HalfSpinModel hQ b ρ hρ 1}
  (hu : cliffordProjection o ρ JV.kahlerForm (toPositiveHalfSpinors o hQ b ρ hρ u) =
    toPositiveHalfSpinors o hQ b ρ hρ u)

omit [Fact (finrank ℝ V = 4)] in
include hJV in
/-- The model complex structure `JV` is orthogonal, since it corresponds under `b` to the unitary
`J₀`. -/
private theorem inner_apply_apply_of_repr_symm (v w : V) : ⟪JV v, JV w⟫ = ⟪v, w⟫ := by
  rw [← b.repr.symm_apply_apply v, ← b.repr.symm_apply_apply w, hJV, hJV,
    LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map, Unitary.inner_map_map]

include hJV hu in
/-- On the canonical line of the model, Clifford multiplication turns `JV` into `i`. -/
private theorem cliffordMul_apply_of_cliffordProjection (w : V) :
    Orientation.HalfSpinModel.cliffordMul (ε' := -1) rfl (JV w) u =
      Complex.I • Orientation.HalfSpinModel.cliffordMul (ε' := -1) rfl w u := by
  apply toEigenspace.injective
  apply Subtype.ext
  have h := ι_apply_apply_of_cliffordProjection_apply_eq_self hQ
    (inner_apply_apply_of_repr_symm b hJV) hu w
  simp only [coe_toPositiveHalfSpinors] at h
  rw [coe_toEigenspace_cliffordMul, h, _root_.map_smul, Submodule.coe_smul,
    coe_toEigenspace_cliffordMul]

include hJV hu in
/-- On the canonical line of the model, Clifford multiplication by `u` is Hermitian up to the factor
`‖u‖²`: `⟪c(w) u, c(w') u⟫ = (⟪w, w'⟫ - i ⟪w, JV w'⟫) ‖u‖²`. -/
private theorem inner_cliffordMul_of_cliffordProjection (w w' : V) :
    ⟪Orientation.HalfSpinModel.cliffordMul (ε' := -1) rfl w u,
      Orientation.HalfSpinModel.cliffordMul (ε' := -1) rfl w' u⟫_ℂ =
      ((⟪w, w'⟫ : ℂ) - ⟪w, JV w'⟫ * Complex.I) * ‖u‖ ^ 2 := by
  rw [← LinearIsometryEquiv.inner_map_map toEigenspace, Submodule.coe_inner,
    coe_toEigenspace_cliffordMul, coe_toEigenspace_cliffordMul, ← coe_toPositiveHalfSpinors,
    inner_ι_apply_ι_apply_of_cliffordProjection_apply_eq_self hQ
      (inner_apply_apply_of_repr_symm b hJV) hρ hu, coe_toPositiveHalfSpinors,
    Submodule.norm_coe, LinearIsometryEquiv.norm_map]

include hJV hu in
/-- **Clifford multiplication on the canonical spinor in every unitary frame**:
`c(v) u₀(x) = [[p, 1], c(κ_p v) u]` for every unitary frame `p` over `x`, where `κ_p` is the vector
frame of `[p, 1]`. -/
theorem cliffordMul_canonicalSpinor_eq_mk {x : X} (p : (unitaryFrameLift hJ hJ₂ hJ₀ hF).P x)
    (v : E x) :
    (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).cliffordMul o hQ b ρ hρ (ε' := -1) rfl x v
        (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x) =
      AssociatedBundle.mk SpinC (canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p)
        (Orientation.HalfSpinModel.cliffordMul (ε' := -1) rfl
          ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).vectorFrame b
            (canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p) v) u) := by
  rw [canonicalSpinor_eq_mk hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu p,
    SpinCStructure.cliffordMul_mk]

include hJV hu in
/-- **Clifford multiplication turns `J` into `i` on the canonical spinor**: `c(J v) u₀ = i c(v) u₀`
on every fibre. Equivalently, `v ↦ c(v) u₀` is complex linear from `(E x, J x)` to `W⁻_x`. -/
theorem cliffordMul_apply_apply_canonicalSpinor {x : X} (v : E x) :
    (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).cliffordMul o hQ b ρ hρ (ε' := -1) rfl x
        (J x v) (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x) =
      Complex.I • (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).cliffordMul o hQ b ρ hρ
        (ε' := -1) rfl x v (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x) := by
  have p : (unitaryFrameLift hJ hJ₂ hJ₀ hF).P x := Classical.arbitrary _
  rw [cliffordMul_canonicalSpinor_eq_mk hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu p,
    cliffordMul_canonicalSpinor_eq_mk hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu p,
    vectorFrame_canonicalSpinCStructureInl_apply_apply hJ hJ₂ hJ₀ hF e h₀ h₂ b hJV p,
    cliffordMul_apply_of_cliffordProjection o hQ b ρ hρ hJV hu, AssociatedBundle.mk_smul_scalar]

include hJV hu in
/-- **`v ↦ c(v) u₀` is Hermitian up to the factor `‖u‖²`**:
`⟪c(v) u₀, c(w) u₀⟫ = (⟪v, w⟫ - i ⟪v, J w⟫) ‖u‖²`. Its real part is `⟪v, w⟫ ‖u‖²`, and the
Hermitian form `⟪v, w⟫ - i ⟪v, J w⟫` is the one of `(E x, J x)` for which `J` is
multiplication by `i`. -/
theorem inner_cliffordMul_canonicalSpinor {x : X} (v w : E x) :
    ⟪(canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).cliffordMul o hQ b ρ hρ (ε' := -1) rfl x v
        (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x),
      (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).cliffordMul o hQ b ρ hρ (ε' := -1) rfl x w
        (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x)⟫_ℂ =
      ((⟪v, w⟫ : ℂ) - ⟪v, J x w⟫ * Complex.I) * ‖u‖ ^ 2 := by
  have p : (unitaryFrameLift hJ hJ₂ hJ₀ hF).P x := Classical.arbitrary _
  rw [cliffordMul_canonicalSpinor_eq_mk hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu p,
    cliffordMul_canonicalSpinor_eq_mk hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu p,
    AssociatedBundle.inner_mk, inner_cliffordMul_of_cliffordProjection o hQ b ρ hρ hJV hu,
    ← vectorFrame_canonicalSpinCStructureInl_apply_apply hJ hJ₂ hJ₀ hF e h₀ h₂ b hJV p,
    LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]

include hJV hu in
/-- **Clifford multiplication on the canonical spinor is continuous** on total spaces: the map
`v ↦ c(v) u₀` from the total space of `E` to that of `W⁻`. -/
theorem continuous_cliffordMul_canonicalSpinor :
    Continuous fun v : TotalSpace F E ↦
      TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ (-1)) v.proj
        ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).cliffordMul o hQ b ρ hρ (ε' := -1) rfl
          v.proj v.snd (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u v.proj)) := by
  refine continuous_iff_continuousAt.2 fun v₀ ↦ ?_
  -- `Trivialization.symm` takes a `Zero` instance on the fibres for its value off the base set; the
  -- unitary frames have none, and the value off `t.baseSet` is never used below.
  let : ∀ y, Zero ((unitaryFrameLift hJ hJ₂ hJ₀ hF).P y) := fun _ ↦ ⟨Classical.arbitrary _⟩
  set t := trivializationAt (Subgroup.centralizer {J₀}) (unitaryFrameLift hJ hJ₂ hJ₀ hF).P v₀.proj
  set s : Set (TotalSpace F E) := TotalSpace.proj ⁻¹' t.baseSet
  have hs : s ∈ nhds v₀ := (FiberBundle.continuous_proj F E).continuousAt.preimage_mem_nhds
    (t.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ v₀.proj))
  -- The local unitary frame `σ y = t.symm y 1`, read at the base point of `v`.
  have hσ : ContinuousOn (fun v : TotalSpace F E ↦
      TotalSpace.mk' (Subgroup.centralizer {J₀}) v.proj (t.symm v.proj 1)) s :=
    (t.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hy ↦ ⟨hy, Set.mem_univ _⟩).comp (FiberBundle.continuous_proj F E).continuousOn
      fun _ hv ↦ hv
  have hinl : ContinuousOn (fun v : TotalSpace F E ↦ TotalSpace.mk' SpinC v.proj
      (canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ (t.symm v.proj 1))) s :=
    (continuous_canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂).comp_continuousOn hσ
  -- The coordinates `(σ y)⁻¹ v` of `v` in the local frame.
  have hframe :
      ContinuousOn (fun v : TotalSpace F E ↦ (t.symm v.proj 1).val.frame.symm v.snd) s :=
    continuousOn_frame_symm_apply (w := fun v ↦ v.snd)
      ((unitaryFrameLift hJ hJ₂ hJ₀ hF).continuous_toFrame.comp_continuousOn hσ)
      continuousOn_id
  -- Model Clifford multiplication on `u` is a linear map out of the finite-dimensional `V`.
  have hmodel : ContinuousOn (fun v : TotalSpace F E ↦
      (Orientation.HalfSpinModel.cliffordMul (ε' := -1) rfl).flip u
        (b.repr.symm ((t.symm v.proj 1).val.frame.symm v.snd))) s :=
    LinearMap.continuous_of_finiteDimensional _ |>.comp_continuousOn
      (b.repr.symm.continuous.comp_continuousOn hframe)
  refine ((hinl.totalSpaceMk_associatedBundleMk hmodel).congr fun v _ ↦ ?_).continuousAt hs
  rw [cliffordMul_canonicalSpinor_eq_mk hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu (t.symm v.proj 1),
    SpinCStructure.vectorFrame_apply_eq_repr_symm, frameAt_canonicalSpinCStructureInl,
    LinearMap.flip_apply]

variable {Jc : Bundle.ContinuousComplexStructure F E} (hJc : ∀ x v, Jc x v = J x v)

include hJV hu hJc in
/-- Clifford multiplication on the canonical spinor, as a complex linear map from `E x` with the
complex structure `J x`: `v ↦ c(v) u₀`. -/
private def cliffordMulCanonicalSpinorLinearMap (x : X) :
    Jc.Fiber x →ₗ[ℂ] (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).halfSpinorBundle o hQ b ρ hρ
      (-1) x where
  toFun v := (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).cliffordMul o hQ b ρ hρ
    (ε' := -1) rfl x (Jc.fiberEquiv x v) (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x)
  map_add' v w := by simp
  map_smul' z v := by
    rw [Bundle.ContinuousComplexStructure.fiberEquiv_smul, map_add, _root_.map_smul,
      _root_.map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hJc,
      cliffordMul_apply_apply_canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu,
      RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, ← add_smul]
    exact congrArg (· • _) (Complex.re_add_im z)

include hJV hu hJc in
private theorem cliffordMulCanonicalSpinorLinearMap_apply {x : X} (v : Jc.Fiber x) :
    cliffordMulCanonicalSpinorLinearMap hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hJc x v =
      (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).cliffordMul o hQ b ρ hρ (ε' := -1) rfl x
        (Jc.fiberEquiv x v) (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x) :=
  (rfl)

include hJV hu hJc in
/-- Clifford multiplication on the canonical spinor is bijective from `E x` onto `W⁻_x`, when the
model positive half-spinors have complex dimension two and `u ≠ 0`. -/
private theorem bijective_cliffordMulCanonicalSpinorLinearMap
    (hrank : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀ : u ≠ 0) (x : X) :
    Function.Bijective
      (cliffordMulCanonicalSpinorLinearMap hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hJc x) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ ?_, fun φ ↦ ?_⟩
  · -- `‖c(v) u₀‖ = ‖v‖ ‖u‖`, and `u ≠ 0`.
    have h := congrArg norm hv
    rw [norm_zero, cliffordMulCanonicalSpinorLinearMap_apply, SpinCStructure.norm_cliffordMul,
      norm_canonicalSpinor, mul_eq_zero, norm_eq_zero, norm_eq_zero] at h
    exact (Jc.fiberEquiv x).injective ((h.resolve_right hu₀).trans (map_zero _).symm)
  · -- In a unitary frame `p`, Clifford multiplication by the model spinor `u` is onto the model
    -- negative half-spinors.
    have p : (unitaryFrameLift hJ hJ₂ hJ₀ hF).P x := Classical.arbitrary _
    set q := canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p
    obtain ⟨φ, rfl⟩ := (AssociatedBundle.mk_bijective (G := SpinC)
      (F := o.HalfSpinModel hQ b ρ hρ (-1)) q).2 φ
    have hψ₀ : (toEigenspace u : W) ≠ 0 := fun h ↦
      hu₀ (toEigenspace.map_eq_zero_iff.1 (Subtype.ext h))
    have h₂' : finrank ℂ (eigenspace (ρ (chirality Q o)) 1) = 2 := by
      rwa [← positiveHalfSpinors_eq_eigenspace]
    set f := cliffordMulEquiv o hQ (toEigenspace u).property hψ₀ h₂'
    refine ⟨(Jc.fiberEquiv x).symm
      (((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).vectorFrame b q).symm
        (f.symm (toEigenspace φ))), ?_⟩
    rw [cliffordMulCanonicalSpinorLinearMap_apply, ContinuousLinearEquiv.apply_symm_apply,
      cliffordMul_canonicalSpinor_eq_mk hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu p,
      LinearIsometryEquiv.apply_symm_apply]
    congr 1
    apply toEigenspace.injective
    apply Subtype.ext
    rw [coe_toEigenspace_cliffordMul, ← coe_cliffordMulEquiv_apply o hQ (toEigenspace u).property
      hψ₀ h₂', LinearEquiv.apply_symm_apply]

/-- **The negative half-spinors of the canonical `Spinᶜ` structure are `(E, J)`**: Clifford
multiplication on the canonical spinor, `v ↦ c(v) u₀(x)`, is a complex linear isomorphism from `E x`
with the complex structure `J x` onto `W⁻_x`, when the model positive half-spinors have complex
dimension two and the model spinor `u` is nonzero. It is Hermitian up to the factor `‖u‖²`
(`TauCeti.OrthonormalFrameBundle.inner_cliffordMul_canonicalSpinor`), and it is continuous on
total spaces
(`TauCeti.OrthonormalFrameBundle.continuous_canonicalNegativeHalfSpinorEquiv`). -/
def canonicalNegativeHalfSpinorEquiv (hrank : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hu₀ : u ≠ 0) (x : X) :
    Jc.Fiber x ≃ₗ[ℂ] (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).halfSpinorBundle o hQ b ρ hρ
      (-1) x :=
  LinearEquiv.ofBijective _
    (bijective_cliffordMulCanonicalSpinorLinearMap hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hJc
      hrank hu₀ x)

/-- The isomorphism `(E x, J x) ≃ W⁻_x` is Clifford multiplication on the canonical spinor:
`v ↦ c(v) u₀(x)`. -/
@[simp]
theorem canonicalNegativeHalfSpinorEquiv_apply (hrank : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hu₀ : u ≠ 0) {x : X} (v : Jc.Fiber x) :
    canonicalNegativeHalfSpinorEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hJc hrank hu₀ x v =
      (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).cliffordMul o hQ b ρ hρ (ε' := -1) rfl x
        (Jc.fiberEquiv x v) (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x) :=
  (rfl)

/-! ### The `(0,1)`-covectors -/

omit [ContinuousFiberNorm F E] in
include hJc in
/-- The complex structure `J x` of the fibre `E x` is orthogonal. -/
private theorem inner_almostComplexStructureAt_apply (x : X) (v w : E x) :
    ⟪Jc.almostComplexStructureAt x v, Jc.almostComplexStructureAt x w⟫ = ⟪v, w⟫ := by
  rw [Bundle.ContinuousComplexStructure.almostComplexStructureAt_apply,
    Bundle.ContinuousComplexStructure.almostComplexStructureAt_apply, hJc, hJc,
    LinearIsometryEquiv.inner_map_map]

/-- **The negative half-spinors of the canonical `Spinᶜ` structure are the `(0,1)`-covectors**:
the complex linear isomorphism `W⁻_x ≃ Λ^(0,1)_x` sending `c(v) u₀(x)` to
`v♭ = ⟪v, ·⟫ - i ⟪J v, ·⟫`, when the model positive half-spinors have complex dimension two and the
model spinor `u` is nonzero. It is the inverse of Clifford multiplication on the canonical spinor
(`TauCeti.OrthonormalFrameBundle.canonicalNegativeHalfSpinorEquiv`) followed by the metric
isomorphism of `(E x, J x)` with its `(0,1)`-covectors
(`TauCeti.AlmostComplexStructure.zeroOneFlatEquiv`). -/
def canonicalNegativeHalfSpinorZeroOneEquiv (hrank : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hu₀ : u ≠ 0) (x : X) :
    (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).halfSpinorBundle o hQ b ρ hρ (-1) x ≃ₗ[ℂ]
      AlmostComplexStructure.zeroOneCovectors (Jc.almostComplexStructureAt x) :=
  -- The fibre `E x` is finite-dimensional, so it is complete.
  have := (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).finiteDimensional_fiber x
  have := FiniteDimensional.completeSpace ℝ (E x)
  (canonicalNegativeHalfSpinorEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hJc hrank hu₀
    x).symm.trans (AlmostComplexStructure.zeroOneFlatEquiv (V := E x)
      (inner_almostComplexStructureAt_apply hJc x))

/-- The isomorphism `W⁻_x ≃ Λ^(0,1)_x` sends `c(v) u₀(x)` to `v♭ = ⟪v, ·⟫ - i ⟪J v, ·⟫`. -/
@[simp]
theorem coe_canonicalNegativeHalfSpinorZeroOneEquiv_cliffordMul
    (hrank : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀ : u ≠ 0) {x : X} (v : E x) :
    (canonicalNegativeHalfSpinorZeroOneEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hJc hrank
        hu₀ x ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).cliffordMul o hQ b ρ hρ
          (ε' := -1) rfl x v (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x)) :
        E x →L[ℝ] ℂ) =
      (Jc.almostComplexStructureAt x).zeroOneFlat v := by
  have h : (canonicalNegativeHalfSpinorEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hJc hrank
      hu₀ x).symm ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).cliffordMul o hQ b ρ hρ
        (ε' := -1) rfl x v (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x)) =
      (Jc.fiberEquiv x).symm v := by
    rw [LinearEquiv.symm_apply_eq, canonicalNegativeHalfSpinorEquiv_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  -- The fibre `E x` is finite-dimensional, so it is complete.
  have := (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).finiteDimensional_fiber x
  have := FiniteDimensional.completeSpace ℝ (E x)
  -- The isomorphism is `canonicalNegativeHalfSpinorEquiv⁻¹` followed by `v ↦ v♭`. Its domain
  -- `Jc.Fiber x` is a type synonym of `E x`, so `LinearEquiv.trans_apply` does not rewrite the
  -- composite, which `rfl` unfolds instead.
  calc _ = (AlmostComplexStructure.zeroOneFlatEquiv (inner_almostComplexStructureAt_apply hJc x)
        ((Jc.fiberEquiv x).symm v) : E x →L[ℝ] ℂ) := by
        rw [← h]
        rfl
    _ = _ := by
      rw [Jc.fiberEquiv_symm_apply, AlmostComplexStructure.coe_zeroOneFlatEquiv_apply]

include hJV hu hJc in
/-- **The isomorphism `W⁻ ≃ Λ^(0,1)` is Hermitian up to the factor `‖u‖² / 2`**: in every
orthonormal basis `f` of `E x`, `2 ⟪c(v) u₀, c(w) u₀⟫ = (∑ᵢ conj (v♭ fᵢ) w♭ fᵢ) ‖u‖²`, the
Hilbert–Schmidt pairing of the `(0,1)`-covectors `v♭` and `w♭`. -/
theorem two_mul_inner_cliffordMul_canonicalSpinor {x : X} {ι : Type*} [Fintype ι]
    (f : OrthonormalBasis ι ℝ (E x)) (v w : E x) :
    2 * ⟪(canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).cliffordMul o hQ b ρ hρ (ε' := -1) rfl x v
        (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x),
      (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).cliffordMul o hQ b ρ hρ (ε' := -1) rfl x w
        (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x)⟫_ℂ =
      (∑ i, conj ((Jc.almostComplexStructureAt x).zeroOneFlat v (f i)) *
        (Jc.almostComplexStructureAt x).zeroOneFlat w (f i)) * ‖u‖ ^ 2 := by
  rw [AlmostComplexStructure.sum_conj_zeroOneFlat_mul_zeroOneFlat
      (inner_almostComplexStructureAt_apply hJc x),
    inner_cliffordMul_canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu,
    Bundle.ContinuousComplexStructure.almostComplexStructureAt_apply, hJc, mul_assoc]

/-! ### The Dirac symbol on the canonical spinor -/

section DiracSymbol

variable {ι : Type*} [Fintype ι]

omit [ContinuousFiberNorm F E] in
include hJc in
/-- On a fibre with an orthonormal basis `f`, the real and imaginary parts of a real-linear
`L : E x → ℂ` are represented by vectors `g₁` and `p`, and `(g₁ + J p)♭ = 2 ∂bar L`. -/
private theorem exists_zeroOneFlat_add_apply_eq {x : X} (f : OrthonormalBasis ι ℝ (E x))
    (L : E x →L[ℝ] ℂ) :
    ∃ g₁ p : E x, (∀ v, ⟪g₁, v⟫ = (L v).re) ∧ (∀ v, ⟪p, v⟫ = (L v).im) ∧
      ∀ w, (Jc.almostComplexStructureAt x).zeroOneFlat (g₁ + Jc.almostComplexStructureAt x p) w =
        L w + Complex.I * L (J x w) := by
  obtain ⟨g₁, p, hre, him⟩ := f.exists_inner_eq_re_and_inner_eq_im L
  refine ⟨g₁, p, hre, him, fun w ↦ ?_⟩
  rw [AlmostComplexStructure.zeroOneFlat_add_apply_apply
      (inner_almostComplexStructureAt_apply hJc x) hre him,
    Bundle.ContinuousComplexStructure.almostComplexStructureAt_apply, hJc]

include hJV hu hJc in
/-- **The Dirac symbol on the canonical spinor is Clifford multiplication by the vector dual to
`2 ∂bar L`.** For a real-linear `L : E x → ℂ`, such as the covariant derivative of `α` at `x`, and
a vector `v` with `v♭ = 2 ∂bar L`, that is `v♭ w = L w + i L (J w)`, in every orthonormal basis `f`
of `E x`, `∑ᵢ L(fᵢ) c(fᵢ) u₀ = c(v) u₀`. -/
theorem sum_smul_cliffordMul_canonicalSpinor_eq_cliffordMul {x : X}
    (f : OrthonormalBasis ι ℝ (E x)) (L : E x →L[ℝ] ℂ) {v : E x}
    (hv : ∀ w, (Jc.almostComplexStructureAt x).zeroOneFlat v w = L w + Complex.I * L (J x w)) :
    ∑ i, L (f i) • (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).cliffordMul o hQ b ρ hρ
        (ε' := -1) rfl x (f i)
        (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x) =
      (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).cliffordMul o hQ b ρ hρ (ε' := -1) rfl x v
        (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x) :=
  -- Clifford multiplication on `u₀` is complex linear for `J`.
  AlmostComplexStructure.sum_smul_apply_eq_apply_of_zeroOneFlat_apply_eq
    (inner_almostComplexStructureAt_apply hJc x) f
    { toFun w := (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).cliffordMul o hQ b ρ hρ
        (ε' := -1) rfl x w (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x)
      map_add' w w' := by simp
      map_smul' r w := by simp }
    (fun w ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk,
        Bundle.ContinuousComplexStructure.almostComplexStructureAt_apply, hJc] using
        cliffordMul_apply_apply_canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu w)
    L (fun w ↦ by
      rw [hv, Bundle.ContinuousComplexStructure.almostComplexStructureAt_apply, hJc])

/-- **The Dirac symbol on the canonical spinor is `2 ∂bar L`** under the identification
`W⁻ = Λ^(0,1)` (`TauCeti.OrthonormalFrameBundle.canonicalNegativeHalfSpinorZeroOneEquiv`): for a
real-linear `L : E x → ℂ` and every orthonormal basis `f` of `E x`, the `(0,1)`-covector of
`∑ᵢ L(fᵢ) c(fᵢ) u₀` is `w ↦ L w + i L (J w)`. -/
theorem coe_canonicalNegativeHalfSpinorZeroOneEquiv_sum_smul_cliffordMul_apply
    (hrank : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀ : u ≠ 0) {x : X}
    (f : OrthonormalBasis ι ℝ (E x)) (L : E x →L[ℝ] ℂ) (w : E x) :
    (canonicalNegativeHalfSpinorZeroOneEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hJc hrank
        hu₀ x (∑ i, L (f i) • (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).cliffordMul o hQ b
          ρ hρ (ε' := -1) rfl x (f i)
          (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x)) : E x →L[ℝ] ℂ) w =
      L w + Complex.I * L (J x w) := by
  simp_rw [map_sum, Submodule.coe_sum, LinearEquiv.map_smul, Submodule.coe_smul,
    coe_canonicalNegativeHalfSpinorZeroOneEquiv_cliffordMul]
  rw [AlmostComplexStructure.sum_smul_zeroOneFlat_apply
      (inner_almostComplexStructureAt_apply hJc x),
    Bundle.ContinuousComplexStructure.almostComplexStructureAt_apply, hJc]

include hJV hu hJc in
/-- **The norm of the Dirac symbol on the canonical spinor**: if `D v = (L v + i L (J v)) / 2` is
the complex-antilinear part of a real-linear `L : E x → ℂ`, then in every orthonormal basis `f` of
`E x`, `‖∑ᵢ L(fᵢ) c(fᵢ) u₀‖ = 2 ‖D‖ ‖u‖`, with the operator norm of `D`. -/
theorem norm_sum_smul_cliffordMul_canonicalSpinor {x : X} (f : OrthonormalBasis ι ℝ (E x))
    (L : E x →L[ℝ] ℂ) {D : E x →L[ℝ] ℂ} (hD : ∀ v, D v = (L v + Complex.I * L (J x v)) / 2) :
    ‖∑ i, L (f i) • (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).cliffordMul o hQ b ρ hρ
        (ε' := -1) rfl x (f i)
        (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x)‖ =
      2 * ‖D‖ * ‖u‖ := by
  obtain ⟨g₁, p, hre, him, hv⟩ := exists_zeroOneFlat_add_apply_eq hJc f L
  rw [sum_smul_cliffordMul_canonicalSpinor_eq_cliffordMul hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu
      hJc f L hv, SpinCStructure.norm_cliffordMul, norm_canonicalSpinor,
    AlmostComplexStructure.norm_eq_norm_add_apply_div_two
      (inner_almostComplexStructureAt_apply hJc x) hre him fun v ↦ by
      rw [hD, Bundle.ContinuousComplexStructure.almostComplexStructureAt_apply, hJc]]
  ring

include hJV hu hJc in
/-- **The Dirac equation on `α u₀ + β` computes `2 ‖∂bar α‖ ‖u‖`**: if
`D v = (L v + i L (J v)) / 2` is the complex-antilinear part of a real-linear `L : E x → ℂ` and
the positive spinors `wᵢ` satisfy `∑ᵢ c(fᵢ) (L(fᵢ) u₀ + wᵢ) = 0` in an orthonormal basis `f` of
`E x`, then `2 ‖D‖ ‖u‖ = ‖∑ᵢ c(fᵢ) wᵢ‖`, so for `u ≠ 0` the remaining terms determine `‖D‖`. For
the Dirac equation `D_A (α u₀ + β) = 0` at `x`, `L` is the covariant derivative of `α` and
`wᵢ = α ∇_{fᵢ} u₀ + ∇_{fᵢ} β`. -/
theorem two_mul_norm_mul_norm_eq_norm_sum_cliffordMul_of_sum_cliffordMul_eq_zero {x : X}
    (f : OrthonormalBasis ι ℝ (E x)) (L : E x →L[ℝ] ℂ) {D : E x →L[ℝ] ℂ}
    (hD : ∀ v, D v = (L v + Complex.I * L (J x v)) / 2)
    {w : ι → (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).halfSpinorBundle o hQ b ρ hρ 1 x}
    (hdirac : ∑ i, (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).cliffordMul o hQ b ρ hρ
      (ε' := -1) rfl x (f i)
      (L (f i) • (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x) + w i) = 0) :
    2 * ‖D‖ * ‖u‖ = ‖∑ i, (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).cliffordMul o hQ b ρ
      hρ (ε' := -1) rfl x (f i) (w i)‖ := by
  simp only [map_add, LinearMap.map_smul, Finset.sum_add_distrib] at hdirac
  rw [← norm_sum_smul_cliffordMul_canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hJc f L
    hD, eq_neg_of_add_eq_zero_left hdirac, norm_neg]

include hJV hu hJc in
/-- **The Dirac symbol on the canonical spinor sees only `∂bar`**: for a nonzero model spinor `u`
and a real-linear `L : E x → ℂ`, in every orthonormal basis `f` of `E x`, `∑ᵢ L(fᵢ) c(fᵢ) u₀`
vanishes exactly when `L` is complex linear, `L (J w) = i L w`. -/
theorem sum_smul_cliffordMul_canonicalSpinor_eq_zero_iff (hu₀ : u ≠ 0) {x : X}
    (f : OrthonormalBasis ι ℝ (E x)) (L : E x →L[ℝ] ℂ) :
    ∑ i, L (f i) • (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).cliffordMul o hQ b ρ hρ
        (ε' := -1) rfl x (f i)
        (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x) = 0 ↔
      ∀ w, L (J x w) = Complex.I * L w := by
  obtain ⟨g₁, p, -, -, hv⟩ := exists_zeroOneFlat_add_apply_eq hJc f L
  -- `v = g₁ + J p` vanishes exactly when `v♭ = 2 ∂bar L` does, that is when `L` is complex linear.
  have hv₀ : g₁ + Jc.almostComplexStructureAt x p = 0 ↔ ∀ w, L (J x w) = Complex.I * L w := by
    rw [← (AlmostComplexStructure.zeroOneFlat_injective
      (J := Jc.almostComplexStructureAt x)).eq_iff, map_zero, ContinuousLinearMap.ext_iff]
    refine forall_congr' fun w ↦ ?_
    rw [hv, zero_apply]
    constructor <;> intro h
    · linear_combination (-Complex.I) * h + L (J x w) * Complex.I_sq
    · linear_combination Complex.I * h + L w * Complex.I_sq
  -- The symbol is `c(v) u₀`, of norm `‖v‖ ‖u‖`, and `u ≠ 0`.
  rw [sum_smul_cliffordMul_canonicalSpinor_eq_cliffordMul hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu
      hJc f L hv, ← hv₀, ← norm_eq_zero, SpinCStructure.norm_cliffordMul, norm_canonicalSpinor]
  simp [hu₀]

end DiracSymbol

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ F = 2 * finrank ℂ G)] [FiniteDimensional ℝ F]

/-- **The isomorphism `(E, J) ≃ W⁻` is continuous** on total spaces. -/
theorem continuous_canonicalNegativeHalfSpinorEquiv
    (hrank : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀ : u ≠ 0) :
    Continuous fun v : TotalSpace G Jc.Fiber ↦
      TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ (-1)) v.proj
        (canonicalNegativeHalfSpinorEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hJc hrank hu₀
          v.proj v.snd) :=
  ((continuous_cliffordMul_canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu).comp
    (Jc.totalSpaceHomeomorph G).continuous).congr fun _ ↦ by
      rw [Function.comp_apply, Bundle.ContinuousComplexStructure.totalSpaceHomeomorph_apply,
        canonicalNegativeHalfSpinorEquiv_apply]

end TauCeti.OrthonormalFrameBundle
