/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Symplectic.Floer.EndLinearization.OrbitFrame.Basic

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Geometry.Manifold.Flow.TimeDependent.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Flow.TimeDependent.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.Geometry.Symplectic.Duality
import TauCeti.Geometry.Symplectic.Hamiltonian.CommutingFlow
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.GraphFrame
import TauCeti.Geometry.Symplectic.QuasiPeriodicFrame

/-!
# Existence of unitary frames near a periodic orbit

Let `x(t) = φ_{0,t}(x)` be a one-periodic orbit of the Hamiltonian flow `φ` of a one-periodic
Hamiltonian `G_t` on a symplectic manifold `(M, ω)`, and let `J_t` be a one-periodic family of
almost complex structures compatible with `ω`. The linearized Floer operator of a map converging to
the orbit is read in a unitary frame `Θ_t(y) : F → T_y M` near the orbit
(`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`). This file proves that such frames exist
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_isUnitaryOrbitFrame`), and that a unitary loop
`g_t : F → F` changes one into another
(`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame.comp_unitary_loop`).

The existence is a statement about the bundle `(TM, J)` along the orbit, not only at each of its
points: the frame has to close up after one period. Along the orbit, take a family `Ψ_t : F → T_x M`
of isomorphisms carrying `Im ⟪·, ·⟫` to `ω` with `dφ_{0,1}(x) ∘ Ψ_{t+1} = Ψ_t`, which exists since
the symplectic group is connected (`TauCeti.SymplecticForm.exists_contDiff_frame_comp_add_one`).
Then `dφ_{0,t}(x) ∘ Ψ_t` is a periodic symplectic frame along the orbit. It need not carry `i` to
`J`, but it gives a unitary frame on a neighbourhood of the graph of the orbit in `S¹ × M`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_isOpen_contMDiffOn_unitary_frame_loop`).

The frame is constructed for all points near the orbit, and it is unitary at all of them, so along
the end of a map `u` converging to the orbit the maps `Θ_t(u(s, t))` form a unitary frame of
`u^* TM`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2 (unitary trivializations along periodic orbits).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 (unitary trivializations).
-/

public section

open Bundle Filter Function Module Set TauCeti.Manifold
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [T2Space M] [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {ω : SmoothTwoForm I M} {G : ℝ → M → ℝ} {x : M}

/-- Where it is defined, the linearized Hamiltonian flow is an isomorphism preserving `ω`. -/
private theorem IsSymplectic.isInvertible_mfderiv_timeDependentFlowOf_and_eval₂
    (hω : ω.IsSymplectic) (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 2 (uncurry G)) {t : ℝ}
    (hx : ((0, t), x) ∈ timeDependentFlowDomain fun t ↦ ω.hamiltonianVectorField (G t)) :
    (mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 t)
        x).IsInvertible ∧
      ∀ v w, ω.eval₂ (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 t x)
          (mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 t) x v)
          (mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 t) x w) =
        ω.eval₂ x v w := by
  have hX := hω.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
    (hG.of_le (by norm_num))
  exact ⟨(isInvertible_mfderiv_iff_injective rfl).2 (injective_mfderiv_timeDependentFlowOf hX hx),
    eval₂_mfderiv_timeDependentFlowOf_of_isHamiltonianVectorField
      (fun _ _ ↦ hω.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _) hω.isClosed
      (fun t _ ↦ hG.comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)) hX hx⟩

/-- **The frame relative to the linearized flow.** Let `Θ_t(y) : F → T_y M` be `C¹` near a
trajectory `γ(t) = φ_{0,t}(x)` of the Hamiltonian flow, and let `Θ_t(γ(t))` be a `C⁴` one-periodic
family of isomorphisms carrying `i` to `J_t` and `Im ⟪·, ·⟫` to `ω`. Then `Θ` is a unitary frame
near the orbit, with the family `Ψ_t = dφ_{0,t}(x)⁻¹ ∘ Θ_t(γ(t))`. -/
private theorem IsSymplectic.exists_isUnitaryOrbitFrame_of_isInvertible [FiniteDimensional ℂ F]
    (hω : ω.IsSymplectic) (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 6 (uncurry G))
    (hx : ∀ t, ((0, t), x) ∈ timeDependentFlowDomain fun t ↦ ω.hamiltonianVectorField (G t))
    {γ : ℝ → M}
    (hγ : (fun t ↦ timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 t x) = γ)
    {J : ℝ → ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y}
    {Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y}
    (hΘ : ∀ v t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, Θ p.1 p.2 v⟩ : TangentBundle I M)) (t, γ t))
    (hΘγ : ∀ v, ContMDiff 𝓘(ℝ, ℝ) I.tangent 4
      fun t ↦ (⟨γ t, Θ t (γ t) v⟩ : TangentBundle I M))
    (hΘp : ∀ v, Periodic (fun t ↦ (⟨γ t, Θ t (γ t) v⟩ : TangentBundle I M)) 1)
    (hΘi : ∀ t, (Θ t (γ t)).IsInvertible)
    (hΘJ : ∀ t v, J t (γ t) (Θ t (γ t) v) = Θ t (γ t) (Complex.I • v))
    (hΘω : ∀ t v w, ω.eval₂ (γ t) (Θ t (γ t) v) (Θ t (γ t) w) = (inner ℂ v w).im) :
    ∃ Ψ : ℝ → F →L[ℝ] E, ω.IsUnitaryOrbitFrame J G x Θ Ψ := by
  subst hγ
  set X := fun t ↦ ω.hamiltonianVectorField (G t)
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 5
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) :=
    hω.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (by simp) hG
  -- The derivative `D t` of the flow at `x` is a linear symplectomorphism.
  let D (t : ℝ) : E →L[ℝ] TangentSpace I (timeDependentFlowOf X 0 t x) :=
    mfderiv I I (timeDependentFlowOf X 0 t) x
  have hD (t : ℝ) := hω.isInvertible_mfderiv_timeDependentFlowOf_and_eval₂
    (hG.of_le (by norm_num)) (hx t)
  have hDω (t : ℝ) (v w : E) : ω.eval₂ (timeDependentFlowOf X 0 t x) (D t v) (D t w) =
      ω.eval₂ x v w := (hD t).2 v w
  let Ψ (t : ℝ) : F →L[ℝ] E := (D t).inverse ∘L Θ t (timeDependentFlowOf X 0 t x)
  have hDΨ (t : ℝ) (v : F) : D t (Ψ t v) = Θ t (timeDependentFlowOf X 0 t x) v :=
    (hD t).1.self_apply_inverse _
  refine ⟨Ψ, hΘ, fun t v ↦ (hDΨ t v).symm, hΘJ, fun t v ↦ ?_, ?_, fun t ↦ ?_, fun t v w ↦ ?_⟩
  · exact (hDΨ (t + 1) v).trans ((eq_of_heq (TotalSpace.mk.inj (hΘp v t)).2).trans (hDΨ t v).symm)
  · -- `ω(Ψ_t v, e) = ω(Θ_t v, D_t e)` is `C⁴` in `t` for every `e`, and `ω` is nondegenerate.
    let τ : SymplecticForm E := hω.isNondegenerate.symplecticFormAt x
    refine contDiff_clm_apply_iff.2 fun v ↦ ?_
    have hτ : ContDiff ℝ 4 fun t ↦ τ.flatEquiv (Ψ t v) := contDiff_clm_apply_iff.2 fun e ↦ by
      refine contMDiff_iff_contDiff.1 fun t ↦ ?_
      refine (Bundle.Trivial.contMDiffAt_mk_iff.1 (ω.contMDiffAt_eval₂ (hΘγ v t)
        (contMDiffAt_totalSpaceMk_mfderiv_timeDependentFlowOf (m := 4) (n := 5) (by norm_num) hX e
          (hx t)))).2.congr_of_eventuallyEq (.of_forall fun u ↦ ?_)
      refine (τ.flatEquiv_apply _ _).trans
        ((hω.isNondegenerate.symplecticFormAt_apply x _ _).trans ?_)
      exact (hDω u _ _).symm.trans (congrArg (ω.eval₂ _ · _) (hDΨ u v))
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
      τ.flatEquiv.symm.contDiff.comp hτ
  · exact (hD t).1.inverse.comp (hΘi t)
  · rw [← hDω t, hDΨ, hDΨ, hΘω]

/-- **A periodic symplectic frame along a periodic orbit.** Along a one-periodic trajectory `γ` of
the Hamiltonian flow there is a `Cⁿ` one-periodic frame of `TM` carrying `Im ⟪·, ·⟫` to `ω`: the
image under the linearized flow of a family `Ψ_t : F → T_x M` of symplectic isomorphisms with
`dφ_{0,1}(x) ∘ Ψ_{t+1} = Ψ_t`. -/
private theorem IsSymplectic.exists_contMDiff_symplectic_frame_orbit [FiniteDimensional ℂ F]
    (hω : ω.IsSymplectic) {n : ℕ∞} (hG : Periodic G 1)
    (hGn : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (n + 2) (uncurry G))
    (hx : ((0, 0 + 1), x) ∈ timeDependentFlowDomain fun t ↦ ω.hamiltonianVectorField (G t))
    (hfix : IsFixedPt (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 (0 + 1)) x)
    (hF : finrank ℝ F = finrank ℝ E) {γ : ℝ → M}
    (hγ : (fun t ↦ timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 t x) = γ) :
    ∃ Φ : ∀ t, F ≃L[ℝ] TangentSpace I (γ t),
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) I.tangent n
        (fun q : ℝ × F ↦ (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M)) ∧
      (∀ v, Periodic (fun t ↦ (⟨γ t, Φ t v⟩ : TangentBundle I M)) 1) ∧
      ∀ t v w, ω.eval₂ (γ t) (Φ t v) (Φ t w) = (inner ℂ v w).im := by
  subst hγ
  set X := fun t ↦ ω.hamiltonianVectorField (G t)
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((n + 1 : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) :=
    hω.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (mod_cast le_top)
      (hGn.of_le (by rw [WithTop.coe_add, add_assoc]; exact le_rfl))
  have hX₁ := hX.of_le (m := 1) (mod_cast le_add_self)
  have hXp : Periodic X 1 := fun t ↦ by simp only [X, hG t]
  have hall := mem_timeDependentFlowDomain_of_isFixedPt hX₁ hXp one_ne_zero hx hfix
  let D (t : ℝ) : E →L[ℝ] TangentSpace I (timeDependentFlowOf X 0 t x) :=
    mfderiv I I (timeDependentFlowOf X 0 t) x
  have hD (t : ℝ) := hω.isInvertible_mfderiv_timeDependentFlowOf_and_eval₂
    (hGn.of_le le_add_self) (hall t)
  have hDω (t : ℝ) (v w : E) : ω.eval₂ (timeDependentFlowOf X 0 t x) (D t v) (D t w) =
      ω.eval₂ x v w := (hD t).2 v w
  -- A quasi-periodic symplectic frame `Ψ` of `T_x M`, for the return map `P = D 1`.
  let τ : SymplecticForm E := hω.isNondegenerate.symplecticFormAt x
  have hτ (v w : E) : τ v w = ω.eval₂ x v w := hω.isNondegenerate.symplecticFormAt_apply x v w
  obtain ⟨Ψ, hΨ, hΨi, hΨω, hΨP⟩ := τ.exists_contDiff_frame_comp_add_one hF
    (mfderiv I I (timeDependentFlowOf X 0 (0 + 1)) x : E →L[ℝ] E) fun v w ↦ by
      have h := hDω (0 + 1) v w
      rw [hfix.eq] at h
      exact (hτ _ _).trans (h.trans (hτ v w).symm)
  choose Φ hΦ using fun t ↦ (hD t).1.comp (hΨi t)
  have hΦD (t : ℝ) (v : F) : Φ t v = D t (Ψ t v) := DFunLike.congr_fun (hΦ t) v
  refine ⟨Φ, fun q ↦ ?_, fun v t ↦ ?_, fun t v w ↦ ?_⟩
  · have h := (contMDiffAt_totalSpaceMk_mfderiv_timeDependentFlowOf_prod le_rfl hX (Ψ q.1 q.2)
      (hall q.1)).comp q (contMDiff_fst.prodMk
        (((hΨ.of_le (mod_cast le_top)).contMDiff.comp contMDiff_fst).clm_apply
          contMDiff_snd)).contMDiffAt
    exact h.congr_of_eventuallyEq (.of_forall fun q ↦
      congrArg (TotalSpace.mk' E (timeDependentFlowOf X 0 q.1 x)) (hΦD q.1 q.2))
  · refine TotalSpace.ext (by simpa only [periodicSolutionsEquivFixedPoints_symm_apply] using
      (mem_periodicSolutions.1 ((periodicSolutionsEquivFixedPoints hX₁ hXp one_ne_zero 0).symm
        ⟨x, hx, hfix⟩).property).2 t) (heq_of_eq ?_)
    refine (hΦD _ v).trans (Eq.trans ?_ (hΦD t v).symm)
    exact (mfderiv_timeDependentFlowOf_add_period_apply_of_isFixedPt hX₁ hXp hx hfix
      (Ψ (t + 1) v) t).trans (congrArg _ (DFunLike.congr_fun (hΨP t) v))
  · rw [hΦD, hΦD, hDω, ← hτ, hΨω]

/-- **Existence of unitary frames near a periodic orbit.** Let `ω` be a symplectic form on `M`,
`G_t` a one-periodic Hamiltonian of class `Cⁿ⁺²`, `4 ≤ n ≤ ∞`, with flow `φ`, and `J_t` a
one-periodic `Cⁿ` family of almost complex structures compatible with `ω`. Let `x` be a fixed point
of `φ_{0,1}`, and `F` a complex inner product space of the real dimension of `M`. Then there are an
open neighbourhood `W` of the graph of the orbit `t ↦ φ_{0,t}(x)` in `S¹ × M` and a family of linear
maps `Θ_t(y) : F → T_y M`, `t ∈ S¹`, which is `Cⁿ` over `W`, consists there of isomorphisms carrying
`i` to `J_t` and `Im ⟪·, ·⟫` to `ω`, and is a unitary frame near the orbit in the sense of
`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`. The orbit may cross itself, and it need not be
nondegenerate or contractible. -/
theorem IsSymplectic.exists_isUnitaryOrbitFrame [FiniteDimensional ℂ F]
    (hω : ω.IsSymplectic) {n : ℕ∞} (hn : 4 ≤ n) (hG : Periodic G 1)
    (hGn : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (n + 2) (uncurry G))
    {J : ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)} (hJp : Periodic J 1)
    (hJ : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJω : ∀ t y, (hω.isNondegenerate.symplecticFormAt y).Compatible (J t y))
    (hF : finrank ℝ F = finrank ℝ E)
    (hx : ((0, 0 + 1), x) ∈ timeDependentFlowDomain fun t ↦ ω.hamiltonianVectorField (G t))
    (hfix : IsFixedPt (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 (0 + 1)) x) :
    ∃ W : Set (AddCircle (1 : ℝ) × M), IsOpen W ∧
      (∀ t : ℝ, ((t : AddCircle (1 : ℝ)),
        timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 t x) ∈ W) ∧
      ∃ (Θ : AddCircle (1 : ℝ) → ∀ y, F →L[ℝ] TangentSpace I y) (Ψ : ℝ → F →L[ℝ] E),
        ω.IsUnitaryOrbitFrame (fun t y ↦ (J t y).toLinearMap.toContinuousLinearMap) G x
          (fun t ↦ Θ t) Ψ ∧
        ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) I.tangent n
          (fun q : (AddCircle (1 : ℝ) × M) × F ↦ (⟨q.1.2, Θ q.1.1 q.1.2 q.2⟩ : TangentBundle I M))
          (W ×ˢ univ) ∧
        ∀ (t : ℝ) y, ((t : AddCircle (1 : ℝ)), y) ∈ W → (Θ t y).IsInvertible ∧
          (∀ v, Θ t y (Complex.I • v) = J t y (Θ t y v)) ∧
          ∀ v w, ω.eval₂ y (Θ t y v) (Θ t y w) = (inner ℂ v w).im := by
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → M,
    (fun t ↦ timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) 0 t x) = γ := ⟨_, rfl⟩
  have hX₁ := (hω.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
    (hGn.of_le (by rw [one_add_one_eq_two]; exact le_add_self)))
  have hall := mem_timeDependentFlowDomain_of_isFixedPt hX₁
    (fun t ↦ by simp only [hG t]) one_ne_zero hx hfix
  have hn₄ : (4 : WithTop ℕ∞) ≤ n := WithTop.coe_le_coe.2 hn
  obtain ⟨Φ, hΦ, hΦp, hΦω⟩ :=
    hω.exists_contMDiff_symplectic_frame_orbit (F := F) hG hGn hx hfix hF hγ
  obtain ⟨W, hW, hγW, Θ, hΘ, hΘW⟩ :=
    hω.isNondegenerate.exists_isOpen_contMDiffOn_unitary_frame_loop hJ hJp hJω hΦ hΦp hΦω
  have hγp : Periodic γ 1 := fun t ↦ congrArg TotalSpace.proj (hΦp 0 t)
  -- The frame, as a function of the real time.
  have hΘt (v : F) (t : ℝ) : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, Θ p.1 p.2 v⟩ : TangentBundle I M)) (t, γ t) :=
    (hΘ.contMDiffAt (x := (((t : AddCircle (1 : ℝ)), γ t), v))
      (prod_mem_nhds (hW.mem_nhds (hγW t)) univ_mem)).comp (t, γ t)
        ((((AddCircle.contMDiff_coe 1 n).comp contMDiff_fst).prodMk contMDiff_snd).prodMk
          contMDiff_const).contMDiffAt
  have hγs : ContMDiff 𝓘(ℝ, ℝ) I n γ := fun t ↦
    ((contMDiff_proj (TangentSpace I : M → Type _)).comp
      (hΦ.comp (contMDiff_id.prodMk (contMDiff_const (c := 0))))) t
  obtain ⟨Ψ, hΨ⟩ := hω.exists_isUnitaryOrbitFrame_of_isInvertible (F := F)
    (J := fun t y ↦ (J t y).toLinearMap.toContinuousLinearMap) (Θ := fun t ↦ Θ t)
    (hGn.of_le ((by norm_num : (6 : WithTop ℕ∞) = 4 + 2).trans_le (add_le_add_left hn₄ 2))) hall hγ
    (fun v t ↦ (hΘt v t).of_le ((by norm_num : (1 : WithTop ℕ∞) ≤ 4).trans hn₄))
    (fun v t ↦ ((hΘt v t).of_le hn₄).comp t
      (contMDiff_id.prodMk (hγs.of_le hn₄)).contMDiffAt)
    (fun v t ↦ by
      simpa only [AddCircle.coe_add_period] using
        congrArg (fun y ↦ (⟨y, Θ t y v⟩ : TangentBundle I M)) (hγp t))
    (fun t ↦ (hΘW t _ (hγW t)).1) (fun t v ↦ ((hΘW t _ (hγW t)).2.1 v).symm)
    fun t ↦ (hΘW t _ (hγW t)).2.2
  exact ⟨W, hW, fun t ↦ (congrFun hγ t).symm ▸ hγW t, Θ, Ψ, hΨ, hΘ, hΘW⟩

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
/-- **Change of the frame by a unitary loop.** If `Θ` is a unitary frame near an orbit, with the
family `Ψ`, and `g_t` is a `C⁴` loop of unitary automorphisms of `F`, then `Θ_t(y) ∘ g_t` is a
unitary frame near the orbit, with the family `Ψ_t ∘ g_t`. -/
theorem IsUnitaryOrbitFrame.comp_unitary_loop [FiniteDimensional ℂ F]
    {J : ℝ → ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y}
    {Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : ℝ → F →L[ℝ] E}
    (h : ω.IsUnitaryOrbitFrame J G x Θ Ψ) {g : ℝ → F ≃ₗᵢ[ℂ] F}
    (hg : ∀ v, ContDiff ℝ 4 fun t ↦ g t v) (hgp : Periodic g 1) :
    ω.IsUnitaryOrbitFrame J G x
      (fun t y ↦ Θ t y ∘L (g t : F →L[ℂ] F).restrictScalars ℝ)
      (fun t ↦ Ψ t ∘L (g t : F →L[ℂ] F).restrictScalars ℝ) where
  contMDiffAt v t := by
    have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
    let b := Module.finBasis ℝ F
    -- Expand `g t v` in a real basis `b`, since the regularity of `Θ` is only given on vectors.
    have hsum := ContMDiffAt.sum_sectionAlong (IX := 𝓘(ℝ, ℝ).prod I) (IB := I) (F := E)
      (V := (TangentSpace I : M → Type _)) (b := fun p : ℝ × M ↦ p.2) Finset.univ
      (fun i p ↦ b.coord i (g p.1 v) • Θ p.1 p.2 (b i)) contMDiffAt_snd fun i _ ↦
        ContMDiffAt.smul_totalSpace
          ((((LinearMap.toContinuousLinearMap (b.coord i)).contDiff.comp
            ((hg v).of_le (by norm_num))).contMDiff.comp contMDiff_fst).contMDiffAt)
          (h.contMDiffAt (b i) t)
    refine hsum.congr_of_eventuallyEq (.of_forall fun p ↦ congrArg (TotalSpace.mk' E p.2) ?_)
    refine (congrArg (Θ p.1 p.2) (b.sum_repr (g p.1 v)).symm).trans ?_
    simp only [map_sum, map_smul, Module.Basis.coord_apply]
  apply_flow t v := h.apply_flow t (g t v)
  apply_I_smul t v := (h.apply_I_smul t (g t v)).trans (congrArg _ (map_smul (g t) _ v).symm)
  mfderiv_add_one t v := by simpa [hgp t] using h.mfderiv_add_one t (g t v)
  contDiff := by
    have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
    exact h.contDiff.clm_comp (contDiff_clm_apply_iff.2 hg)
  isInvertible t := (h.isInvertible t).comp
    ⟨(g t).toContinuousLinearEquiv.restrictScalars ℝ, rfl⟩
  eval₂_apply t v w := (h.eval₂_apply t (g t v) (g t w)).trans
    (congrArg Complex.im ((g t).inner_map_map v w))

end TauCeti.SmoothTwoForm
