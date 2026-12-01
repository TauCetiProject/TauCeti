/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Contactomorphism
public import TauCeti.Geometry.Contact.Hamiltonian.Linearization
public import TauCeti.Geometry.Manifold.DifferentialForm.Flow.TimeDependent
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.RestPoint
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# Time-dependent contact Hamiltonian flows

Let `α` be a contact form on a finite-dimensional boundaryless manifold `M`, with Reeb vector field
`R_α` and contact distribution `ξ = ker α`, and let `G : ℝ → M → ℝ` be a time-dependent
Hamiltonian, jointly smooth in time and point. At each time `u` the contact Hamiltonian vector
field `X_{G_u}` (`TauCeti.SmoothForm.contactHamiltonianVectorField`) is defined by
`α(X_{G_u}) = G_u` and `ι_{X_{G_u}} dα = (R_α G_u) α - dG_u`. This file studies the
time-dependent flow `φ_{s,t}` of `u ↦ X_{G_u}` (`TauCeti.timeDependentFlowOf`), wherever it is
defined; no completeness is assumed.

* **Regularity.** The field `(u, x) ↦ X_{G_u}(x)` is jointly `C^n` when `G` is jointly `C^(n+1)`,
  over any parameter manifold.
* **Rescaling.** Since `L_{X_{G_u}} α = (R_α G_u) α`, the flow rescales the contact form along each
  trajectory: `(φ_{s,t}^* α)ₓ = exp (∫ₛᵗ (R_α G_u)(φ_{s,u} x) du) αₓ`. So every time map is a
  coorientation-preserving contactomorphism between open subsets of `M`.
* **Second-order zeros.** At a point `p` where every `G_u` vanishes together with its
  differential, every `X_{G_u}` vanishes, so the flow fixes `p` for all times. The rescaling
  factor at `p` is `1`, since `R_α G_u` vanishes there, so the differential of `φ_{s,t}` at `p`
  preserves `α_p`, hence the contact hyperplane `ξ_p`, and it preserves `dα_p` on `ξ_p`. Near a
  set `K` of such points, the time map from `s` to `t` is a partial diffeomorphism whose source
  and target are open neighbourhoods of `K`, fixing `K` pointwise and pulling `α` back to positive
  multiples of itself. Neither `K` nor `M` need be compact: the trajectories through `K` are
  stationary and the domain of the flow is open.
* **The linearized flow.** At such a point `p`, the differentials `A(u) = dφ_{s,u}(p)`, operators
  on `T_p M`, solve the variational equation `A'(t) = L_t A(t)` for the linearization `L_t` of
  `X_{G_t}` at `p` (`TauCeti.hasDerivAt_mfderiv_timeDependentFlowOf_of_forall_eq_zero`), and `L_t`
  is determined by the Hessian of `G_t` at `p` (`TauCeti.criticalHessian`): it takes values in
  `ξ_p`, and `dα_p(L_t w, v) = -Hess G_t (p) (w, v)` for every `v ∈ ξ_p`
  (`fderiv_mpullbackWithin_contactHamiltonianVectorField_apply_eq_iff`, in the namespace
  `TauCeti.SmoothForm.IsContactForm`).

These are the properties of the correcting flow in the isotropic neighbourhood theorem of contact
geometry. There a time-dependent Hamiltonian, quadratic in the normal directions of an isotropic
submanifold `N` and vanishing to second order along `N`, is used to realize a prescribed path of
conformally symplectic normal maps: its flow is defined on a neighbourhood of `N` up to time `1`,
fixes `N` and its contact line, and its linearization along `N` is computed from the Hessian of the
Hamiltonian.

## Main results

All declarations are in the namespace `TauCeti.SmoothForm.IsContactForm`.

* `contMDiff_contactHamiltonianVectorField_uncurry`: joint regularity of the contact Hamiltonian
  vector fields of a family of functions.
* `mpullback_timeDependentFlowOf_contactHamiltonianVectorField`: the flow rescales `α`.
* `mpullback_timeDependentFlowOf_contactHamiltonianVectorField_of_jet_eq_zero`,
  `apply_mfderiv_timeDependentFlowOf_contactHamiltonianVectorField`: at a second-order zero of the
  Hamiltonian, the flow preserves `α`.
* `mextDeriv_mfderiv_timeDependentFlowOf_contactHamiltonianVectorField`: there its differential
  preserves `dα` on `ξ`.
* `exists_partialDiffeomorph_mpullback_eq_smul_of_jet_eq_zero`: the time maps near a set of
  second-order zeros.
* `hasDerivAt_mfderiv_timeDependentFlowOf_contactHamiltonianVectorField_iff`: the variational
  equation at a second-order zero, with its velocity characterized through the Hessian.

## References

* Hansjörg Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced
  Mathematics 109 (2008), Sections 2.3 (contact Hamiltonians and their flows) and 2.5 (the
  isotropic neighbourhood theorem).
* Andreas Kriegl and Peter W. Michor, *The Convenient Setting of Global Analysis*, Mathematical
  Surveys and Monographs 53, American Mathematical Society (1997), Section 43.
-/

public section

noncomputable section

open Bundle Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothForm.IsContactForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {α : SmoothForm I M ℝ 1}

/-! ### Families of contact Hamiltonians -/

section Family

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {n : WithTop ℕ∞} {G : N → M → ℝ}

/-- **The Reeb derivatives of a family of functions.** For a contact form `α` and a family of
functions `G : N → M → ℝ` which is jointly `C^(n+1)`, the derivatives `(a, x) ↦ (R_α G_a)(x)` of
its members along the Reeb vector field form a jointly `C^n` function, for `n ≤ ∞`. -/
theorem contMDiff_mvfderiv_reebVectorField_uncurry (hα : α.IsContactForm) (hn : n ≤ ∞)
    (hG : ContMDiff (J.prod I) 𝓘(ℝ) (n + 1) (uncurry G)) :
    ContMDiff (J.prod I) 𝓘(ℝ) n
      fun q : N × M ↦ mvfderiv I (G q.1) q.2 (α.reebVectorField q.2) :=
  fun q ↦ (hG.contMDiff_totalSpaceMk_mvfderiv_uncurry q).clm_bundle_apply_scalar
    (((hα.contMDiff_reebVectorField.of_le hn) q.2).comp q contMDiffAt_snd)

/-- **Regularity of families of contact Hamiltonian vector fields.** For a contact form `α` and a
family of functions `G : N → M → ℝ` which is jointly `C^(n+1)`, the contact Hamiltonian vector
fields `(a, x) ↦ X_{G_a}(x)` form a jointly `C^n` map into the tangent bundle, for `n ≤ ∞`. For
`N = ℝ` this is the regularity in time and space of the contact Hamiltonian vector field of a
time-dependent Hamiltonian. -/
theorem contMDiff_contactHamiltonianVectorField_uncurry (hα : α.IsContactForm) (hn : n ≤ ∞)
    (hG : ContMDiff (J.prod I) 𝓘(ℝ) (n + 1) (uncurry G)) :
    ContMDiff (J.prod I) I.tangent n fun q : N × M ↦
      (⟨q.2, α.contactHamiltonianVectorField (G q.1) q.2⟩ : TangentBundle I M) := by
  intro q
  simp only [contactHamiltonianVectorField_def]
  -- The covector `(G_a + R_α G_a) α - dG_a` is jointly `C^n` along the projection to `M`.
  have hc : ContMDiffAt (J.prod I) 𝓘(ℝ) n
      (fun q : N × M ↦ G q.1 q.2 + mvfderiv I (G q.1) q.2 (α.reebVectorField q.2)) q :=
    ((hG q).of_le le_self_add).add (hα.contMDiff_mvfderiv_reebVectorField_uncurry hn hG q)
  have hcov : ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n (fun q : N × M ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) q.2
        ((G q.1 q.2 + mvfderiv I (G q.1) q.2 (α.reebVectorField q.2)) •
            degreeOneEquiv α q.2 - mvfderiv I (G q.1) q.2)) q :=
    (hc.smul_totalSpace ((((degreeOneEquiv α).contMDiff q.2).of_le hn).comp q
      contMDiffAt_snd)).sub_sectionAlong
        (hG.contMDiff_totalSpaceMk_mvfderiv_uncurry q)
  -- Apply the inverse contact flat map, which is smooth where `α` is contact.
  have hflat : ContMDiffAt (J.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (fun q : N × M ↦
      TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) q.2
        (α.contactFlat q.2)) q :=
    (contMDiff_contactFlat α q.2).comp q contMDiffAt_snd
  exact ((ContMDiffAt.clm_bundle_inverse (b := Prod.snd) (ϕ := fun q : N × M ↦ α.contactFlat q.2)
    hflat (isInvertible_contactFlat_of_isContactFormAt
      (isContactForm_iff_forall_isContactFormAt.1 hα q.2))).of_le hn).clm_bundle_apply hcov

end Family

/-! ### The time-dependent flow -/

variable [I.Boundaryless] [T2Space M] {G : ℝ → M → ℝ}

/-- **A time-dependent contact Hamiltonian flow rescales the contact form.** For a contact form
`α` and a jointly `C²` time-dependent Hamiltonian `G`, wherever the time-dependent flow `φ` of the
contact Hamiltonian vector fields `X_{G_u}` is defined from `(s, x)` up to time `t`, it pulls `α`
back at `x` to `exp (∫ₛᵗ (R_α G_u)(φ_{s,u} x) du) • αₓ`. -/
theorem mpullback_timeDependentFlowOf_contactHamiltonianVectorField (hα : α.IsContactForm)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 2 (uncurry G)) {s t : ℝ} {x : M}
    (h : ((s, t), x) ∈
      timeDependentFlowDomain fun u ↦ α.contactHamiltonianVectorField (G u)) :
    TauCeti.mpullback I I
        (timeDependentFlowOf (fun u ↦ α.contactHamiltonianVectorField (G u)) s t) α.val x =
      Real.exp (∫ u in s..t, mvfderiv I (G u)
          (timeDependentFlowOf (fun u ↦ α.contactHamiltonianVectorField (G u)) s u x)
          (α.reebVectorField
            (timeDependentFlowOf (fun u ↦ α.contactHamiltonianVectorField (G u)) s u x))) •
        α.val x := by
  set X : ℝ → (x : M) → TangentSpace I x := fun u ↦ α.contactHamiltonianVectorField (G u)
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      fun q : ℝ × M ↦ (⟨q.2, X q.1 q.2⟩ : TangentBundle I M) :=
    hα.contMDiff_contactHamiltonianVectorField_uncurry (by simp) (hG.of_le (by norm_num))
  refine mpullback_timeDependentFlowOf_apply_eq_exp_integral_smul hX
    (g := fun u y ↦ mvfderiv I (G u) y (α.reebVectorField y))
    (hα.contMDiff_mvfderiv_reebVectorField_uncurry (G := G) (n := 0) (by simp)
      (hG.of_le (by norm_num))).continuous α.mdifferentiable (fun u _ ↦ ?_) h
  -- At each time, `L_{X_{G_u}} α = (R_α G_u) α` by Cartan's formula.
  exact (hα.isContactHamiltonianVectorField_contactHamiltonianVectorField (G u)).mlieDerivForm_eq
    ((hX.comp ((contMDiff_const (c := u)).prodMk contMDiff_id)).mdifferentiable one_ne_zero)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- At a point where the Hamiltonian vanishes to second order at all times, every contact
Hamiltonian vector field of the family vanishes. -/
private theorem contactHamiltonianVectorField_eq_zero_of_jet {p : M}
    (hp : ∀ u, G u p = 0 ∧ mvfderiv I (G u) p = 0) (u : ℝ) :
    α.contactHamiltonianVectorField (G u) p = 0 :=
  α.contactHamiltonianVectorField_eq_zero_of_jet_eq_zero (hp u).1 (hp u).2

/-- **A time-dependent contact Hamiltonian flow preserves the contact form at second-order zeros
of the Hamiltonian.** For a contact form `α` and a jointly `C²` time-dependent Hamiltonian `G`,
let `p` be a point where every `G_u` vanishes together with its differential. Then the flow `φ` of
the contact Hamiltonian vector fields is defined at `p` for all times and fixes it, and
`(φ_{s,t}^* α)_p = α_p`: the rescaling factor is `1` at `p`. -/
theorem mpullback_timeDependentFlowOf_contactHamiltonianVectorField_of_jet_eq_zero
    (hα : α.IsContactForm) (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 2 (uncurry G)) {p : M}
    (hp : ∀ u, G u p = 0 ∧ mvfderiv I (G u) p = 0) (s t : ℝ) :
    TauCeti.mpullback I I
        (timeDependentFlowOf (fun u ↦ α.contactHamiltonianVectorField (G u)) s t) α.val p =
      α.val p := by
  rw [hα.mpullback_timeDependentFlowOf_contactHamiltonianVectorField hG
    (mem_timeDependentFlowDomain_of_forall_eq_zero
      (contactHamiltonianVectorField_eq_zero_of_jet hp) s t)]
  set X : ℝ → (x : M) → TangentSpace I x := fun u ↦ α.contactHamiltonianVectorField (G u)
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      fun q : ℝ × M ↦ (⟨q.2, X q.1 q.2⟩ : TangentBundle I M) :=
    hα.contMDiff_contactHamiltonianVectorField_uncurry (by simp) (hG.of_le (by norm_num))
  -- The flow fixes `p`, where the rescaling rate `R_α G_u` vanishes.
  have hrate (u : ℝ) : mvfderiv I (G u) (timeDependentFlowOf X s u p)
      (α.reebVectorField (timeDependentFlowOf X s u p)) = 0 := by
    rw [timeDependentFlowOf_eq_self_of_forall_eq_zero hX
      (contactHamiltonianVectorField_eq_zero_of_jet hp) s u, (hp u).2, zero_apply]
  simp only [hrate, intervalIntegral.integral_zero, Real.exp_zero, one_smul]

/-- **The differential of a time-dependent contact Hamiltonian flow preserves the contact form at
second-order zeros of the Hamiltonian.** For a contact form `α` and a jointly `C²` time-dependent
Hamiltonian `G`, let `p` be a point where every `G_u` vanishes together with its differential.
Then the differential at `p` of the flow `φ_{s,t}` of the contact Hamiltonian vector fields
preserves `α_p`: `α_p(dφ_{s,t}(p) v) = α_p(v)`. In particular it preserves the contact hyperplane
`ξ_p`, and it induces the identity on the contact line `T_p M ⧸ ξ_p`. -/
theorem apply_mfderiv_timeDependentFlowOf_contactHamiltonianVectorField (hα : α.IsContactForm)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 2 (uncurry G)) {p : M}
    (hp : ∀ u, G u p = 0 ∧ mvfderiv I (G u) p = 0) (s t : ℝ) (v : TangentSpace I p) :
    α.val p ![mfderiv I I
        (timeDependentFlowOf (fun u ↦ α.contactHamiltonianVectorField (G u)) s t) p v] =
      α.val p ![v] := by
  have h := congrArg (· ![v])
    (hα.mpullback_timeDependentFlowOf_contactHamiltonianVectorField_of_jet_eq_zero hG hp s t)
  set X : ℝ → (x : M) → TangentSpace I x := fun u ↦ α.contactHamiltonianVectorField (G u)
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      fun q : ℝ × M ↦ (⟨q.2, X q.1 q.2⟩ : TangentBundle I M) :=
    hα.contMDiff_contactHamiltonianVectorField_uncurry (by simp) (hG.of_le (by norm_num))
  rw [TauCeti.mpullback_apply, timeDependentFlowOf_eq_self_of_forall_eq_zero hX
    (contactHamiltonianVectorField_eq_zero_of_jet hp) s t] at h
  -- The two sides differ only in how the one-element family of vectors is written.
  rw [← h]
  congr 1
  funext i
  fin_cases i
  rfl

/-- **The time map of a time-dependent contact Hamiltonian flow near a set of second-order
zeros.** Let `α` be a contact form on a boundaryless finite-dimensional manifold, `G` a jointly
smooth time-dependent Hamiltonian, and `K` a set of points at each of which every `G_u` vanishes
together with its differential. Then for all times `s` and `t` the time map `φ_{s,t}` of the flow
of the contact Hamiltonian vector fields is a smooth partial diffeomorphism of `M` whose source and
target are open neighbourhoods of `K`, which fixes every point of `K` and pulls `α` back to a
positive multiple of `α` on its source. Neither `K` nor `M` need be compact, and `K` need not be
closed. -/
theorem exists_partialDiffeomorph_mpullback_eq_smul_of_jet_eq_zero (hα : α.IsContactForm)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (uncurry G)) {K : Set M}
    (hK : ∀ p ∈ K, ∀ u, G u p = 0 ∧ mvfderiv I (G u) p = 0) (s t : ℝ) :
    ∃ φ : PartialDiffeomorph I I M M ∞,
      ⇑φ = timeDependentFlowOf (fun u ↦ α.contactHamiltonianVectorField (G u)) s t ∧
      K ⊆ φ.source ∧ K ⊆ φ.target ∧ (∀ p ∈ K, φ p = p) ∧
      ∀ x ∈ φ.source, ∃ c : ℝ, 0 < c ∧ TauCeti.mpullback I I φ α.val x = c • α.val x := by
  set X : ℝ → (x : M) → TangentSpace I x := fun u ↦ α.contactHamiltonianVectorField (G u)
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      fun q : ℝ × M ↦ (⟨q.2, X q.1 q.2⟩ : TangentBundle I M) :=
    hα.contMDiff_contactHamiltonianVectorField_uncurry le_rfl (by simpa using hG)
  have hφ : ⇑(timeDependentFlowPartialDiffeomorph le_top hX s t) = timeDependentFlowOf X s t :=
    funext (timeDependentFlowPartialDiffeomorph_apply le_top hX s t)
  have hK' (p : M) (hp : p ∈ K) : ∀ u, X u p = 0 :=
    contactHamiltonianVectorField_eq_zero_of_jet (hK p hp)
  refine ⟨timeDependentFlowPartialDiffeomorph le_top hX s t, hφ,
    fun p hp ↦ (mem_timeDependentFlowPartialDiffeomorph_source_iff le_top hX).2
      (mem_timeDependentFlowDomain_of_forall_eq_zero (hK' p hp) s t),
    fun p hp ↦ (mem_timeDependentFlowPartialDiffeomorph_target_iff le_top hX).2
      (mem_timeDependentFlowDomain_of_forall_eq_zero (hK' p hp) t s),
    fun p hp ↦ hφ ▸ timeDependentFlowOf_eq_self_of_forall_eq_zero (hX.of_le (by simp))
      (hK' p hp) s t,
    fun x hx ↦ ⟨_, Real.exp_pos _, hφ ▸
      hα.mpullback_timeDependentFlowOf_contactHamiltonianVectorField (hG.of_le (by simp))
        ((mem_timeDependentFlowPartialDiffeomorph_source_iff le_top hX).1 hx)⟩⟩

/-- **The differential of a time-dependent contact Hamiltonian flow preserves `dα` on the contact
hyperplane at second-order zeros of the Hamiltonian.** For a contact form `α` and a jointly smooth
time-dependent Hamiltonian `G`, let `p` be a point where every `G_u` vanishes together with its
differential. Then the differential at `p` of the flow `φ_{s,t}` of the contact Hamiltonian vector
fields preserves `dα_p` on the contact hyperplane `ξ_p`:
`dα_p(dφ_{s,t}(p) v, dφ_{s,t}(p) w) = dα_p(v, w)` for `v, w ∈ ξ_p`. With
`TauCeti.SmoothForm.IsContactForm.apply_mfderiv_timeDependentFlowOf_contactHamiltonianVectorField`,
it restricts to a linear symplectomorphism of `(ξ_p, dα_p)`. -/
theorem mextDeriv_mfderiv_timeDependentFlowOf_contactHamiltonianVectorField
    (hα : α.IsContactForm) (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (uncurry G)) {p : M}
    (hp : ∀ u, G u p = 0 ∧ mvfderiv I (G u) p = 0) (s t : ℝ) {v w : TangentSpace I p}
    (hv : v ∈ α.kerDistribution p) (hw : w ∈ α.kerDistribution p) :
    mextDeriv α.val p
        ![mfderiv I I (timeDependentFlowOf (fun u ↦ α.contactHamiltonianVectorField (G u)) s t) p v,
          mfderiv I I (timeDependentFlowOf (fun u ↦ α.contactHamiltonianVectorField (G u)) s t) p
            w] =
      mextDeriv α.val p ![v, w] := by
  obtain ⟨φ, hφ, hsource, -, hfix, hpull⟩ :=
    hα.exists_partialDiffeomorph_mpullback_eq_smul_of_jet_eq_zero hG
      (K := {p}) (fun _ hq ↦ (Set.mem_singleton_iff.1 hq) ▸ hp) s t
  -- At `p`, the time map pulls `α` back to `1 • α`.
  have h1 : TauCeti.mpullback I I φ α.val p = (1 : ℝ) • α.val p := by
    rw [one_smul, hφ]
    exact hα.mpullback_timeDependentFlowOf_contactHamiltonianVectorField_of_jet_eq_zero
      (hG.of_le (by simp)) hp s t
  have h := φ.mextDeriv_mfderiv_eq_mul_of_mpullback_eq_smul
    (fun y hy ↦ (hpull y hy).imp fun _ hc ↦ hc.2) (hsource rfl)
    (isContactForm_iff_forall_isContactFormAt.1 hα p) h1
    (RoughForm.mem_ker.2 (mem_kerDistribution.1 hv))
    (RoughForm.mem_ker.2 (mem_kerDistribution.1 hw))
  rwa [hfix p rfl, one_mul, hφ] at h

/-- **The variational equation of a time-dependent contact Hamiltonian flow at a second-order
zero of the Hamiltonian.** For a contact form `α` and a jointly `C³` time-dependent Hamiltonian
`G`, let `p` be a point where every `G_u` vanishes together with its differential, so that the
flow `φ` of the contact Hamiltonian vector fields fixes `p` and its differentials
`A(u) = dφ_{s,u}(p)` are operators on `T_p M`. Then `A` has derivative `B` at time `t` exactly when,
for every `w`, the vector `B w` lies in the contact hyperplane `ξ_p` and
`dα_p(B w, v) = -Hess G_t (p) (A(t) w, v)` for every `v ∈ ξ_p`, for the Hessian
`TauCeti.criticalHessian` of `G_t` at its critical point `p`. Since `dα_p` is nondegenerate on
`ξ_p`, these conditions determine `B`: it is `L_t A(t)` for the linearization `L_t` of the contact
Hamiltonian vector field of `G_t` at `p`, which takes values in `ξ_p` and is computed from the
Hessian of `G_t`. -/
theorem hasDerivAt_mfderiv_timeDependentFlowOf_contactHamiltonianVectorField_iff
    (hα : α.IsContactForm)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry G)) {p : M}
    (hp : ∀ u, G u p = 0 ∧ mvfderiv I (G u) p = 0) (s t : ℝ)
    (B : TangentSpace I p →L[ℝ] TangentSpace I p) :
    HasDerivAt (F := E →L[ℝ] E) (fun u ↦ mfderiv I I
        (timeDependentFlowOf (fun u ↦ α.contactHamiltonianVectorField (G u)) s u) p) B t ↔
      ∀ w, B w ∈ α.kerDistribution p ∧ ∀ v ∈ α.kerDistribution p, mextDeriv α.val p ![B w, v] =
        -criticalHessian I (G t) p (mfderiv I I
          (timeDependentFlowOf (fun u ↦ α.contactHamiltonianVectorField (G u)) s t) p w) v := by
  set X : ℝ → (x : M) → TangentSpace I x := fun u ↦ α.contactHamiltonianVectorField (G u)
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      fun q : ℝ × M ↦ (⟨q.2, X q.1 q.2⟩ : TangentBundle I M) :=
    hα.contMDiff_contactHamiltonianVectorField_uncurry (by simp) (hG.of_le (by norm_num))
  -- The linearized flow solves `A' = L_t A`, for the linearization `L_t` of `X_{G_t}` at `p`.
  have hd := hasDerivAt_mfderiv_timeDependentFlowOf_of_forall_eq_zero hX
    (contactHamiltonianVectorField_eq_zero_of_jet hp) s t
  -- The slice `G_t` is `C²`, and `p` is a second-order zero of it.
  have hGt : ContMDiff I 𝓘(ℝ) 2 (G t) :=
    (hG.of_le (by norm_num)).comp ((contMDiff_const (c := t)).prodMk contMDiff_id)
  have hL (w : TangentSpace I p) :=
    hα.fderiv_mpullbackWithin_contactHamiltonianVectorField_apply_eq_iff hGt (hp t).1 (hp t).2
      (mfderiv I I (timeDependentFlowOf X s t) p w)
  constructor
  · intro h w
    exact (hL w _).1 (by rw [h.unique hd]; rfl)
  · intro h
    exact hd.congr_deriv (ContinuousLinearMap.ext fun w ↦ (hL w (B w)).2 (h w))

end TauCeti.SmoothForm.IsContactForm
