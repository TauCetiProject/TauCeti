/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Connector
public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Prod

/-!
# The Cartan form in the connection splitting

Let `V → M` be a vector bundle of finite rank with first-jet bundle `J¹V`, and let `∇` be a smooth
covariant derivative on `V`. The connection splitting
(`TauCeti.FirstJetBundle.connectionDiffeomorph`) is a diffeomorphism

`Φ_∇ : J¹V ≃ V ⊕ Hom(TM, V)`, `j ↦ (z j, ∇ j)`,

over the identity of `M`, recording a first jet by its value and its covariant derivative. This
file transports the `V`-valued Cartan form of `J¹V` (`TauCeti.FirstJetBundle.cartanForm`) to the
direct sum, where it is the one-form

`θ_∇ = ∇z - p`

(`TauCeti.FirstJetBundle.splitCartanForm`): at a point `(v, A)` over `x`, with `z` and `p` the
tautological fibre coordinates, it sends a tangent vector `ζ` to `K (dz ζ) - A (dπ ζ)`, where `K`
is the connector of `∇` (`IsCovariantDerivativeOn.connector`), so that `K (dz ζ)` is the covariant
derivative of `z` along `ζ`, and `π` is the projection to `M`. It takes values in the fibre `Vₓ`,
so for a real line bundle `V` it is a one-form with values in a line bundle which may be
nontrivial: this is the twisted one-jet model of a neighbourhood of a Legendrian submanifold whose
contact line is `V`.

* **The splitting pulls `θ_∇` back to the Cartan form.** `θ_∇ (dΦ_∇ ζ) = θ ζ` for every tangent
  vector `ζ` of `J¹V` (`TauCeti.FirstJetBundle.splitCartanForm_mfderiv_connectionDiffeomorph`).
  Indeed `z ∘ Φ_∇` is the value map of `J¹V`, `π ∘ Φ_∇` is its projection and the homomorphism
  component of `Φ_∇ j` is `∇ j`, so this is the identity `θ = ∇z - p` of the Cartan form
  (`TauCeti.FirstJetBundle.cartanForm_apply_eq_connector_sub`). Hence the differential of `Φ_∇`
  carries the Cartan distribution of `J¹V` onto the kernel of `θ_∇`
  (`TauCeti.FirstJetBundle.cartanDistribution_eq_comap_mfderiv_connectionDiffeomorph`).
* **Change of connection.** For a second smooth covariant derivative `∇'`, the composite
  `Φ_∇' ∘ Φ_∇⁻¹` is the fibre shift `(v, A) ↦ (v, A - (∇ - ∇') v)`
  (`TauCeti.FirstJetBundle.connectionDiffeomorph_symm_trans_apply`), and it pulls `θ_∇'` back to
  `θ_∇` (`TauCeti.FirstJetBundle.splitCartanForm_mfderiv_connectionDiffeomorph_symm_trans`). So
  the models of two connections are identified by a fibre shift preserving the forms themselves,
  not only their kernels (`TauCeti.FirstJetBundle.`
  `splitCartanDistribution_eq_comap_mfderiv_connectionDiffeomorph_symm_trans`).

For the trivial line bundle `M × ℝ` with the connection `d + a`, the direct sum is `T*M × ℝ`, and
the splitting pulls the form `dz + z a - λ` of `TauCeti.CotangentBundle.connectionOneJetForm` back
to the Cartan form; for the flat connection this form is `dz - Σ pᵢ dqᵢ` in coordinates. That case
is treated in coordinates in `TauCeti.Geometry.Contact.OneJet.TrivialLine`.

## Main definitions

* `TauCeti.FirstJetBundle.splitCartanForm hcov`: the `V`-valued one-form `∇z - p` on the total
  space of `V ⊕ Hom(TM, V)`.
* `TauCeti.FirstJetBundle.splitCartanDistribution hcov`: its kernel.

## Main results

* `TauCeti.FirstJetBundle.splitCartanForm_mfderiv_connectionDiffeomorph`: the connection splitting
  pulls `∇z - p` back to the Cartan form.
* `TauCeti.FirstJetBundle.cartanDistribution_eq_comap_mfderiv_connectionDiffeomorph`: the
  Cartan distribution is the preimage of the kernel of `∇z - p` under the splitting.
* `TauCeti.FirstJetBundle.splitCartanForm_surjective`: `∇z - p` is onto the fibres of `V`.
* `TauCeti.FirstJetBundle.splitCartanForm_mfderiv_connectionDiffeomorph_symm_trans`: the fibre
  shift between the splittings of two connections pulls one form `∇'z - p` back to the other.

## References

* I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), §11.11 (the connector) and §17 (connections and first jets).
* S. Courte and S. Guillermou, *Introduction to symplectic and contact geometry*, course notes,
  Université Grenoble Alpes (2018), Section 3 (the one-jet model of a Legendrian submanifold with
  values in its contact line).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti.FirstJetBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle 1 F V I]
  {cov cov' : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[𝕜] V x)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

section Form

variable (hcov : IsCovariantDerivativeOn F cov)

/-- **The one-form `∇z - p` of the connection splitting.** On the total space of the direct sum
`V ⊕ Hom(TM, V)`, at a point `(v, A)` over `x`, the `Vₓ`-valued covector which sends a tangent
vector `ζ` to `K (dz ζ) - A (dπ ζ)`. Here `z` is the projection onto the summand `V`, `π` the
projection to `M` and `K` the connector of `∇` at `v`, so `K (dz ζ)` is the covariant derivative of
the tautological section `z` along `ζ`. The connection splitting pulls it back to the Cartan form of
`J¹V` (`TauCeti.FirstJetBundle.splitCartanForm_mfderiv_connectionDiffeomorph`). -/
def splitCartanForm
    (q : TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x)) :
    TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) q →L[𝕜] V q.proj :=
  hcov.connector (TotalSpace.mk' F q.proj q.snd.1) ∘L
      mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, F))
        (fun q' : TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) ↦
          TotalSpace.mk' F q'.proj q'.snd.1) q -
    q.snd.2 ∘L mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) I
      (π (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x)) q

/-- The form `∇z - p` at `(v, A)` sends `ζ` to the connector of `∇` applied to the derivative of
the value component along `ζ`, minus `A` applied to the derivative of the base point. -/
@[simp]
theorem splitCartanForm_apply
    (q : TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x))
    (ζ : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) q) :
    splitCartanForm hcov q ζ =
      hcov.connector (TotalSpace.mk' F q.proj q.snd.1)
          (mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, F))
            (fun q' : TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) ↦
              TotalSpace.mk' F q'.proj q'.snd.1) q ζ) -
        q.snd.2 (mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) I
          (π (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x)) q ζ) :=
  (rfl)

/-- The kernel of the one-form `∇z - p` on the total space of `V ⊕ Hom(TM, V)`. The connection
splitting carries the Cartan distribution of `J¹V` onto it
(`TauCeti.FirstJetBundle.cartanDistribution_eq_comap_mfderiv_connectionDiffeomorph`). -/
def splitCartanDistribution
    (q : TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x)) :
    Submodule 𝕜 (TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) q) :=
  LinearMap.ker (splitCartanForm hcov q :
    TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) q →ₗ[𝕜] V q.proj)

/-- The kernel of `∇z - p` at `q` is the kernel of the form at `q`. -/
theorem splitCartanDistribution_def
    (q : TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x)) :
    splitCartanDistribution hcov q =
      LinearMap.ker (splitCartanForm hcov q :
        TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) q →ₗ[𝕜] V q.proj) :=
  (rfl)

/-- A tangent vector lies in the kernel of `∇z - p` exactly when the form vanishes on it. -/
theorem mem_splitCartanDistribution_iff_splitCartanForm_eq_zero
    {q : TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x)}
    {ζ : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) q} :
    ζ ∈ splitCartanDistribution hcov q ↔ splitCartanForm hcov q ζ = 0 :=
  LinearMap.mem_ker

/-- **The form `∇z - p` along a map.** For a map `f` into the total space of `V ⊕ Hom(TM, V)`,
differentiable at `y`, the form `∇z - p` at `f y` sends `df_y ζ` to the connector of `∇` applied
to the derivative of the value component `z ∘ f` along `ζ`, minus the homomorphism component of
`f y` applied to the derivative of the base point `π ∘ f`. -/
theorem splitCartanForm_mfderiv_comp
    {f : N → TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x)} {y : N}
    (hf : MDiffAt f y) (ζ : TangentSpace I' y) :
    splitCartanForm hcov (f y) (mfderiv I' (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) f y ζ) =
      hcov.connector (TotalSpace.mk' F (f y).proj (f y).snd.1)
          (mfderiv I' (I.prod 𝓘(𝕜, F))
            ((fun q : TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) ↦
              TotalSpace.mk' F q.proj q.snd.1) ∘ f) y ζ) -
        (f y).snd.2 (mfderiv I' I
          (π (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) ∘ f) y ζ) := by
  have hz := mfderiv_comp_apply (x := y)
    ((Bundle.Prod.contMDiff_fst (n := 1) _).mdifferentiableAt one_ne_zero) hf ζ
  have hπ := mfderiv_comp_apply (x := y)
    ((contMDiff_proj (fun x ↦ V x × (TangentSpace I x →L[𝕜] V x))).mdifferentiableAt
      (n := 1) one_ne_zero) hf ζ
  rw [hz, hπ, splitCartanForm_apply]

/-- The form `∇z - p` at a point `q` over `x` is onto `Vₓ`: it sends the velocity of the vertical
line `r ↦ q + r • (w, 0)` to `w`. So it identifies the quotient of the tangent space at `q` by the
kernel of `∇z - p` with `Vₓ`. -/
theorem splitCartanForm_surjective
    (q : TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x)) :
    Function.Surjective (splitCartanForm hcov q) := fun w ↦ by
  obtain ⟨x, v, A⟩ := q
  -- The vertical line `γ` through `(v, A)` in the direction `(w, 0)`.
  set γ := fun r : 𝕜 ↦
    TotalSpace.mk' (F × (E →L[𝕜] F)) (E := V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) x
      (((v, A) : V x × (TangentSpace I x →L[𝕜] V x)) + r • (w, 0)) with hγ_def
  have hγ : MDiffAt γ 0 := (TauCeti.Manifold.hasMFDerivAt_totalSpaceMk_add_smul (IB := I)
    (F := F × (E →L[𝕜] F)) (V := V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) x
    ((v, A) : V x × (TangentSpace I x →L[𝕜] V x))
    ((w, 0) : V x × (TangentSpace I x →L[𝕜] V x))).mdifferentiableAt
  refine ⟨mfderiv 𝓘(𝕜) (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) γ 0 (1 : 𝕜), ?_⟩
  have h0 : γ 0 = ⟨x, (v, A)⟩ := by simp only [hγ_def, zero_smul, add_zero]
  have h := splitCartanForm_mfderiv_comp hcov hγ (1 : 𝕜)
  rw [h0] at h
  refine h.trans ?_
  -- Along `γ` the value component is the line `r ↦ v + r • w` in `Vₓ`, and the base point is
  -- constant.
  have hzγ : (fun q : TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) ↦
      TotalSpace.mk' F q.proj q.snd.1) ∘ γ = fun r ↦ TotalSpace.mk' F x (v + r • w) := by
    funext r
    simp only [hγ_def, Function.comp_apply, Prod.fst_add, Prod.smul_fst]
  have hπγ : π (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) ∘ γ =
      fun _ ↦ x := by
    funext r
    simp only [hγ_def, Function.comp_apply]
  have hdπγ : mfderiv 𝓘(𝕜) I
      (π (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) ∘ γ) 0 (1 : 𝕜) = 0 := by
    rw [hπγ]
    exact DFunLike.congr_fun (mfderiv_const (I := 𝓘(𝕜)) (I' := I) (c := x) (x := (0 : 𝕜))) (1 : 𝕜)
  rw [hdπγ, map_zero, sub_zero, hzγ]
  -- The connector's base point `⟨⟨x, (v, A)⟩.proj, ⟨x, (v, A)⟩.snd.1⟩` is `⟨x, v⟩` by projection.
  exact hcov.connector_mfderiv_add_smul x v w

end Form

section Diffeomorph

variable [FiniteDimensional 𝕜 E] {n : ℕ∞ω}
  [ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I] [ContMDiffVectorBundle (n + 1) F V I]
  (hcov : IsCovariantDerivativeOn F cov)
  (hsm : ∀ x, ContMDiffCovariantDerivativeOn F n cov (trivializationAt F V x).baseSet)

/-- **The connection splitting pulls `∇z - p` back to the Cartan form.** For a `C^n` covariant
derivative `∇` with `1 ≤ n`, the splitting `Φ_∇ : J¹V ≃ V ⊕ Hom(TM, V)` sends a first jet `j` to
`Φ_∇ j = (z j, ∇ j)` (`TauCeti.FirstJetBundle.connectionDiffeomorph_apply`), and there
`θ_∇ (dΦ_∇ ζ) = θ ζ` for every tangent vector `ζ` of `J¹V` at `j`, where `θ` is the Cartan form of
`J¹V` and `θ_∇ = ∇z - p`. -/
theorem splitCartanForm_mfderiv_connectionDiffeomorph (hn : 1 ≤ n)
    (j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V))
    (ζ : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j) :
    splitCartanForm hcov
        ⟨j.proj, ((value I F j.proj j.snd, covariantDerivative hcov j.proj j.snd) :
          V j.proj × (TangentSpace I j.proj →L[𝕜] V j.proj))⟩
        (mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
          (connectionDiffeomorph hcov hsm) j ζ) =
      cartanForm I F V j ζ := by
  have hΦ : MDiffAt (connectionDiffeomorph hcov hsm) j :=
    (connectionDiffeomorph hcov hsm).mdifferentiable (ne_of_gt (zero_lt_one.trans_le hn)) j
  -- The value component of the splitting is the value map of `J¹V`, and the splitting lies over
  -- the identity of `M`.
  have hzΦ : (fun q : TotalSpace (F × (E →L[𝕜] F))
        (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) ↦ TotalSpace.mk' F q.proj q.snd.1) ∘
      connectionDiffeomorph hcov hsm =
        fun p ↦ TotalSpace.mk' F p.proj (value I F p.proj p.snd) := by
    funext p
    rw [Function.comp_apply, connectionDiffeomorph_apply]
  have hπΦ : π (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) ∘
      connectionDiffeomorph hcov hsm = π (F × (E →L[𝕜] F)) (FirstJetBundle I F V) := by
    funext p
    rw [Function.comp_apply, connectionDiffeomorph_apply]
  have h := splitCartanForm_mfderiv_comp hcov hΦ ζ
  rw [hzΦ, hπΦ, connectionDiffeomorph_apply] at h
  refine h.trans ?_
  rw [cartanForm_apply_eq_connector_sub hcov j ζ]

/-- **The Cartan distribution in the connection splitting.** For a `C^n` covariant derivative `∇`
with `1 ≤ n`, the Cartan distribution of `J¹V` is the preimage, under the differential of the
splitting `Φ_∇`, of the kernel of `∇z - p`. -/
theorem cartanDistribution_eq_comap_mfderiv_connectionDiffeomorph (hn : 1 ≤ n)
    (j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)) :
    cartanDistribution I F V j =
      (splitCartanDistribution hcov (connectionDiffeomorph hcov hsm j)).comap
        (mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
          (connectionDiffeomorph hcov hsm) j).toLinearMap := by
  ext ζ
  rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    mem_splitCartanDistribution_iff_splitCartanForm_eq_zero,
    mem_cartanDistribution_iff_cartanForm_eq_zero, connectionDiffeomorph_apply]
  exact iff_of_eq
    (congrArg (· = 0) (splitCartanForm_mfderiv_connectionDiffeomorph hcov hsm hn j ζ).symm)

variable {hcov} in
/-- **Change of connection.** For two `C^n` covariant derivatives `∇` and `∇'` with `1 ≤ n`, the
composite `Φ_∇' ∘ Φ_∇⁻¹` of the two splittings is the fibre shift
`(v, A) ↦ (v, A - (∇ - ∇') v)` of `V ⊕ Hom(TM, V)`
(`TauCeti.FirstJetBundle.connectionDiffeomorph_symm_trans_apply`), and it pulls the form
`∇'z - p` back to `∇z - p`. -/
theorem splitCartanForm_mfderiv_connectionDiffeomorph_symm_trans (hn : 1 ≤ n)
    (hcov' : IsCovariantDerivativeOn F cov')
    (hsm' : ∀ x, ContMDiffCovariantDerivativeOn F n cov' (trivializationAt F V x).baseSet)
    (q : TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x))
    (ζ : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) q) :
    splitCartanForm hcov'
        ⟨q.proj, ((q.snd.1, q.snd.2 - hcov.difference hcov' q.proj q.snd.1) :
          V q.proj × (TangentSpace I q.proj →L[𝕜] V q.proj))⟩
        (mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
          ((connectionDiffeomorph hcov hsm).symm.trans (connectionDiffeomorph hcov' hsm')) q ζ) =
      splitCartanForm hcov q ζ := by
  have hn0 : n ≠ 0 := ne_of_gt (zero_lt_one.trans_le hn)
  -- Write `q = Φ_∇ j` and `ζ = dΦ_∇ ξ`.
  obtain ⟨j, rfl⟩ : ∃ j, connectionDiffeomorph hcov hsm j = q :=
    ⟨_, (connectionDiffeomorph hcov hsm).apply_symm_apply q⟩
  obtain ⟨ξ, rfl⟩ :=
    (((connectionDiffeomorph hcov hsm).isLocalDiffeomorph j).isInvertible_mfderiv hn0).surjective ζ
  -- The shift after `Φ_∇` is `Φ_∇'`.
  have hS : ((connectionDiffeomorph hcov hsm).symm.trans (connectionDiffeomorph hcov' hsm')) ∘
      connectionDiffeomorph hcov hsm = connectionDiffeomorph hcov' hsm' := by
    funext p
    rw [Function.comp_apply, Diffeomorph.coe_trans, Function.comp_apply,
      Diffeomorph.symm_apply_apply]
  have hdS := mfderiv_comp_apply (x := j)
    (((connectionDiffeomorph hcov hsm).symm.trans
      (connectionDiffeomorph hcov' hsm')).mdifferentiable hn0 _)
    ((connectionDiffeomorph hcov hsm).mdifferentiable hn0 j) ξ
  rw [hS] at hdS
  rw [← hdS, connectionDiffeomorph_apply]
  -- In the splitting of `∇`, the first jet `j` has homomorphism `∇ j`, and the shift sends it to
  -- `∇ j - (∇ - ∇') (z j) = ∇' j`.
  dsimp only
  rw [← covariantDerivative_sub_covariantDerivative hcov hcov' (mem_univ _), sub_sub_cancel]
  exact (splitCartanForm_mfderiv_connectionDiffeomorph hcov' hsm' hn j ξ).trans
    (splitCartanForm_mfderiv_connectionDiffeomorph hcov hsm hn j ξ).symm

variable {hcov} in
/-- **Change of connection on the kernels.** The fibre shift `Φ_∇' ∘ Φ_∇⁻¹` between the splittings
of two `C^n` covariant derivatives, `1 ≤ n`, carries the kernel of `∇z - p` onto the kernel of
`∇'z - p`. -/
theorem splitCartanDistribution_eq_comap_mfderiv_connectionDiffeomorph_symm_trans (hn : 1 ≤ n)
    (hcov' : IsCovariantDerivativeOn F cov')
    (hsm' : ∀ x, ContMDiffCovariantDerivativeOn F n cov' (trivializationAt F V x).baseSet)
    (q : TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x)) :
    splitCartanDistribution hcov q =
      (splitCartanDistribution hcov'
          ((connectionDiffeomorph hcov hsm).symm.trans (connectionDiffeomorph hcov' hsm') q)).comap
        (mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
          ((connectionDiffeomorph hcov hsm).symm.trans
            (connectionDiffeomorph hcov' hsm')) q).toLinearMap := by
  ext ζ
  rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    mem_splitCartanDistribution_iff_splitCartanForm_eq_zero,
    mem_splitCartanDistribution_iff_splitCartanForm_eq_zero,
    ← splitCartanForm_mfderiv_connectionDiffeomorph_symm_trans hsm hn hcov' hsm',
    connectionDiffeomorph_symm_trans_apply]

end Diffeomorph

end TauCeti.FirstJetBundle
