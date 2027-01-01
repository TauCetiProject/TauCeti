/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.Multivector.Bivector
public import TauCeti.Geometry.Manifold.Multivector.Rank
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Splitting charts of a bivector field

Let `π` be a bivector field on a manifold `M`. A *splitting chart* of `π` is a partial
diffeomorphism `Φ = (p, q, y)` from `M` to `((ι → ℝ) × (ι → ℝ)) × F`, for a finite index type `ι`
and a normed space `F`, in which

`π = ∑ᵢ ∂_{pᵢ} ∧ ∂_{qᵢ} + θ`

for a bivector field `θ` on `F`, the *transverse* bivector field, which does not depend on `(p, q)`
(`TauCeti.MultivectorField.IsSplittingChart`). These are the coordinates of the Weinstein splitting
theorem. The equation is stated on covectors: `π` takes the pullbacks of two covectors `α`, `β` of
the model space to `∑ᵢ (α(∂_{pᵢ}) β(∂_{qᵢ}) - α(∂_{qᵢ}) β(∂_{pᵢ}))` plus the value of `θ` on their
restrictions to `F`. On functions it says that the bracket is the sum of the canonical bracket in
`(p, q)` and the bracket of `θ` in `y`
(`TauCeti.MultivectorField.IsSplittingChart.apply_mvfderiv_comp`); in particular the coordinates are
canonical, `{pᵢ, qⱼ} = δᵢⱼ` (`TauCeti.MultivectorField.IsSplittingChart.apply_mvfderiv_fst_snd`).

A bivector field with a splitting chart and `ι` nonempty does not vanish on the chart domain
(`TauCeti.MultivectorField.IsSplittingChart.apply_ne_zero`); the zero bivector field has splitting
charts with `ι` empty (`PartialDiffeomorph.isSplittingChart_zero`). In general the rank of `π` on
the chart domain is twice the number of canonical pairs plus the rank of `θ`
(`TauCeti.MultivectorField.IsSplittingChart.rank_eq`).

## References

* A. Weinstein, *The local structure of Poisson manifolds*, J. Differential Geom. 18 (1983),
  523–557, Theorem 2.1.
* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), Theorem 3.2.
-/

public section

noncomputable section

open Manifold
open scoped ContDiff

namespace TauCeti.MultivectorField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A partial diffeomorphism `Φ = (p, q, y)` from `M` to `((ι → ℝ) × (ι → ℝ)) × F` is a *splitting
chart* of the bivector field `π` with transverse bivector field `θ` on `F` if in it
`π = ∑ᵢ ∂_{pᵢ} ∧ ∂_{qᵢ} + θ`. -/
def IsSplittingChart (π : MultivectorField I M 2)
    (Φ : PartialDiffeomorph I 𝓘(ℝ, ((ι → ℝ) × (ι → ℝ)) × F) M (((ι → ℝ) × (ι → ℝ)) × F) ∞)
    (θ : MultivectorField 𝓘(ℝ, F) F 2) : Prop :=
  ∀ x ∈ Φ.source, ∀ α β : ((ι → ℝ) × (ι → ℝ)) × F →L[ℝ] ℝ,
    π x ![α.comp (mvfderiv I Φ x), β.comp (mvfderiv I Φ x)] =
      ∑ i, (α ((Pi.single i 1, 0), 0) * β ((0, Pi.single i 1), 0) -
        α ((0, Pi.single i 1), 0) * β ((Pi.single i 1, 0), 0)) +
      θ (Φ x).2 ![α.comp (.inr ℝ _ F), β.comp (.inr ℝ _ F)]

variable {π : MultivectorField I M 2}
  {Φ : PartialDiffeomorph I 𝓘(ℝ, ((ι → ℝ) × (ι → ℝ)) × F) M (((ι → ℝ) × (ι → ℝ)) × F) ∞}
  {θ : MultivectorField 𝓘(ℝ, F) F 2}

/-- The defining equation of a splitting chart, on pairs of covectors of the model space. -/
theorem isSplittingChart_iff : IsSplittingChart π Φ θ ↔
    ∀ x ∈ Φ.source, ∀ α β : ((ι → ℝ) × (ι → ℝ)) × F →L[ℝ] ℝ,
      π x ![α.comp (mvfderiv I Φ x), β.comp (mvfderiv I Φ x)] =
        ∑ i, (α ((Pi.single i 1, 0), 0) * β ((0, Pi.single i 1), 0) -
          α ((0, Pi.single i 1), 0) * β ((Pi.single i 1, 0), 0)) +
        θ (Φ x).2 ![α.comp (.inr ℝ _ F), β.comp (.inr ℝ _ F)] :=
  Iff.rfl

/-- **The zero structure.** Every partial diffeomorphism to `F` is a splitting chart of the zero
bivector field, with no canonical pairs and zero transverse bivector field. -/
@[simp]
theorem _root_.PartialDiffeomorph.isSplittingChart_zero [IsEmpty ι]
    (Φ : PartialDiffeomorph I 𝓘(ℝ, ((ι → ℝ) × (ι → ℝ)) × F) M (((ι → ℝ) × (ι → ℝ)) × F) ∞) :
    IsSplittingChart (0 : MultivectorField I M 2) Φ 0 := by
  simp [isSplittingChart_iff]

namespace IsSplittingChart

/-- **The bracket in a splitting chart.** For functions `f`, `g` of the coordinates `(p, q, y)`, the
bivector field takes the differentials of `f ∘ Φ` and `g ∘ Φ` to
`∑ᵢ (∂f/∂pᵢ ∂g/∂qᵢ - ∂f/∂qᵢ ∂g/∂pᵢ)` plus the value of `θ` on the differentials of `f` and `g`
along `F`. -/
theorem apply_mvfderiv_comp (h : IsSplittingChart π Φ θ) {x : M} (hx : x ∈ Φ.source)
    (f g : ((ι → ℝ) × (ι → ℝ)) × F → ℝ) :
    π x ![mvfderiv I (f ∘ Φ) x, mvfderiv I (g ∘ Φ) x] =
      ∑ i, (fderiv ℝ f (Φ x) ((Pi.single i 1, 0), 0) * fderiv ℝ g (Φ x) ((0, Pi.single i 1), 0) -
        fderiv ℝ f (Φ x) ((0, Pi.single i 1), 0) * fderiv ℝ g (Φ x) ((Pi.single i 1, 0), 0)) +
      θ (Φ x).2 ![(fderiv ℝ f (Φ x)).comp (.inr ℝ _ F), (fderiv ℝ g (Φ x)).comp (.inr ℝ _ F)] := by
  have hΦ : IsLocalDiffeomorphAt I 𝓘(ℝ, ((ι → ℝ) × (ι → ℝ)) × F) ∞ Φ x :=
    isLocalDiffeomorphAt_of_eqOn hx (Set.eqOn_refl _ _)
  have hd (k : ((ι → ℝ) × (ι → ℝ)) × F → ℝ) :
      mvfderiv I (k ∘ Φ) x = (fderiv ℝ k (Φ x)).comp (mvfderiv I Φ x) := by
    ext v
    rw [hΦ.mvfderiv_comp (by simp), ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      mvfderiv_eq_fderiv_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]
    -- The tangent spaces of the model space are the model space, by definition.
    rfl
  rw [hd f, hd g, h x hx]

/-- A splitting chart restricts to a splitting chart on every open set. -/
theorem restrOpen (h : IsSplittingChart π Φ θ) {s : Set M} (hs : IsOpen s) :
    IsSplittingChart π (Φ.restrOpen s hs) θ := by
  rw [isSplittingChart_iff, PartialDiffeomorph.restrOpen_source, PartialDiffeomorph.coe_restrOpen]
  exact fun x hx ↦ h x hx.1

/-- **The coordinates `(p, q)` of a splitting chart are canonical:** `{pᵢ, qⱼ} = δᵢⱼ`. -/
theorem apply_mvfderiv_fst_snd (h : IsSplittingChart π Φ θ) {x : M} (hx : x ∈ Φ.source)
    (i j : ι) : π x ![mvfderiv I (fun z ↦ (Φ z).1.1 i) x, mvfderiv I (fun z ↦ (Φ z).1.2 j) x] =
      if i = j then 1 else 0 := by
  -- The coordinates are linear functions of `(p, q, y)`, and the transverse term vanishes on them.
  let P : ((ι → ℝ) × (ι → ℝ)) × F →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).comp
      (.fst ℝ _ F))
  let Q : ((ι → ℝ) × (ι → ℝ)) × F →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).comp
      (.fst ℝ _ F))
  have hθ : θ (Φ x).2 ![P.comp (.inr ℝ _ F), Q.comp (.inr ℝ _ F)] = 0 :=
    (θ (Φ x).2).map_coord_zero 0
      (ContinuousLinearMap.ext fun v ↦ by simp [P] : P.comp (.inr ℝ _ F) = 0)
  refine (h.apply_mvfderiv_comp hx P Q).trans ?_
  rw [P.fderiv, Q.fderiv, hθ]
  simp [P, Q, Pi.single_apply]

/-- A bivector field with at least one canonical pair of coordinates in a splitting chart does not
vanish on the domain of the chart. -/
theorem apply_ne_zero [Nonempty ι] (h : IsSplittingChart π Φ θ) {x : M} (hx : x ∈ Φ.source) :
    π x ≠ 0 := by
  intro h0
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h1 := h.apply_mvfderiv_fst_snd hx i i
  rw [h0, ite_eq_left rfl] at h1
  exact zero_ne_one h1

omit [Fintype ι] in
/-- A covector of the model space that vanishes on the coordinate directions of `(p, q)` is the
pullback of its restriction to `F`. -/
private theorem comp_inr_comp_snd [Finite ι] {α : ((ι → ℝ) × (ι → ℝ)) × F →L[ℝ] ℝ}
    (hp : ∀ i, α ((Pi.single i 1, 0), 0) = 0) (hq : ∀ i, α ((0, Pi.single i 1), 0) = 0) :
    (α.comp (.inr ℝ _ F)).comp (.snd ℝ _ F) = α := by
  have h1 : (α.comp (.inl ℝ _ F)).comp (.inl ℝ (ι → ℝ) (ι → ℝ)) = 0 :=
    ContinuousLinearMap.coe_injective <| LinearMap.pi_ext' fun i ↦ LinearMap.ext_ring (hp i)
  have h2 : (α.comp (.inl ℝ _ F)).comp (.inr ℝ (ι → ℝ) (ι → ℝ)) = 0 :=
    ContinuousLinearMap.coe_injective <| LinearMap.pi_ext' fun i ↦ LinearMap.ext_ring (hq i)
  have h12 : α.comp (.inl ℝ _ F) = 0 := ContinuousLinearMap.prod_ext (by simp [h1]) (by simp [h2])
  refine ContinuousLinearMap.prod_ext ?_ (by ext; simp)
  rw [h12]
  ext <;> exact map_zero α

/-- In a splitting chart, the covectors `η` with `π_x(η, ·) = 0` are the pullbacks of the covectors
`γ` of `F` with `θ(γ, ·) = 0`. -/
private theorem forall_apply_eq_zero_iff (h : IsSplittingChart π Φ θ) {x : M} (hx : x ∈ Φ.source)
    {η : TangentSpace I x →L[ℝ] ℝ} :
    (∀ ζ : TangentSpace I x →L[ℝ] ℝ, π x ![η, ζ] = 0) ↔
      ∃ γ : F →L[ℝ] ℝ, (∀ δ : F →L[ℝ] ℝ, θ (Φ x).2 ![γ, δ] = 0) ∧
        (γ.comp (.snd ℝ _ F)).comp (mvfderiv I Φ x) = η := by
  have hinr (γ : F →L[ℝ] ℝ) : (γ.comp (.snd ℝ ((ι → ℝ) × (ι → ℝ)) F)).comp (.inr ℝ _ F) = γ :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  obtain ⟨e, he⟩ := Φ.isInvertible_mvfderiv (by simp) hx
  have hcomp (ζ : TangentSpace I x →L[ℝ] ℝ) :
      (ζ.comp (e.symm : _ →L[ℝ] TangentSpace I x)).comp (mvfderiv I Φ x) = ζ := by
    ext v
    simp [← he]
  refine ⟨fun hη ↦ ?_, ?_⟩
  · let α : ((ι → ℝ) × (ι → ℝ)) × F →L[ℝ] ℝ := η.comp (e.symm : _ →L[ℝ] TangentSpace I x)
    have hα : α.comp (mvfderiv I Φ x) = η := hcomp η
    have hβ (β : ((ι → ℝ) × (ι → ℝ)) × F →L[ℝ] ℝ) := (h x hx α β).symm.trans
      (hα ▸ hη (β.comp (mvfderiv I Φ x)))
    -- Pairing with `dqᵢ` and `dpᵢ` gives the components of `α` along `∂_{pᵢ}` and `∂_{qᵢ}`.
    have hzero (β : (ι → ℝ) × (ι → ℝ) →L[ℝ] ℝ) :
        θ (Φ x).2 ![α.comp (.inr ℝ _ F), (β.comp (.fst ℝ _ F)).comp (.inr ℝ _ F)] = 0 :=
      (θ (Φ x).2).map_coord_zero 1
        (ContinuousLinearMap.ext fun v ↦ by simp : (β.comp (.fst ℝ _ F)).comp (.inr ℝ _ F) = 0)
    have hp (i : ι) : α ((Pi.single i 1, 0), 0) = 0 := by
      let β := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp (.snd ℝ (ι → ℝ) _)
      have := hβ (β.comp (.fst ℝ _ F))
      rw [hzero β] at this
      simpa [β, Pi.single_apply] using this
    have hq (i : ι) : α ((0, Pi.single i 1), 0) = 0 := by
      let β := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp (.fst ℝ _ (ι → ℝ))
      have := hβ (β.comp (.fst ℝ _ F))
      rw [hzero β] at this
      simpa [β, Pi.single_apply] using this
    refine ⟨α.comp (.inr ℝ _ F), fun γ ↦ ?_, ?_⟩
    · have h0 : θ (Φ x).2 ![α.comp (.inr ℝ _ F),
          (γ.comp (.snd ℝ ((ι → ℝ) × (ι → ℝ)) F)).comp (.inr ℝ _ F)] = 0 := by
        simpa [hp, hq] using hβ (γ.comp (.snd ℝ _ F))
      exact (congrArg (fun δ : F →L[ℝ] ℝ ↦ θ (Φ x).2 ![α.comp (.inr ℝ _ F), δ])
        (hinr γ)).symm.trans h0
    · exact (congrArg (·.comp (mvfderiv I Φ x)) (comp_inr_comp_snd hp hq)).trans hα
  · rintro ⟨γ, hγ, rfl⟩ ζ
    -- The covector `γ ∘ snd` has no components along `∂_{pᵢ}` and `∂_{qᵢ}`, so only `θ` remains.
    have hθ (δ' : F →L[ℝ] ℝ) :
        θ (Φ x).2 ![(γ.comp (.snd ℝ ((ι → ℝ) × (ι → ℝ)) F)).comp (.inr ℝ _ F), δ'] = 0 :=
      (congrArg (fun δ : F →L[ℝ] ℝ ↦ θ (Φ x).2 ![δ, _]) (hinr γ)).trans (hγ _)
    rw [← hcomp ζ]
    exact (h x hx _ _).trans ((congrArg₂ (· + ·) (Finset.sum_eq_zero fun i _ ↦ by simp)
      (hθ _)).trans (add_zero 0))

/-- **The rank in a splitting chart.** On the domain of a splitting chart, the rank of the bivector
field is twice the number of canonical pairs plus the rank of the transverse bivector field. -/
theorem rank_eq [FiniteDimensional ℝ F] (h : IsSplittingChart π Φ θ) {x : M}
    (hx : x ∈ Φ.source) : π.rank x = 2 * Fintype.card ι + θ.rank (Φ x).2 := by
  obtain ⟨e, -⟩ := Φ.isInvertible_mvfderiv (by simp) hx
  have : FiniteDimensional ℝ E := Module.Finite.equiv e.symm.toLinearEquiv
  have hE : Module.finrank ℝ E = 2 * Fintype.card ι + Module.finrank ℝ F := by
    rw [show Module.finrank ℝ E = _ from e.toLinearEquiv.finrank_eq]
    simp [Module.finrank_prod]
    omega
  -- Pulling back covectors of `F` is injective and identifies the kernels of `θ` and `π`.
  let L : (F →L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
    (ContinuousLinearMap.precomp ℝ ((ContinuousLinearMap.snd ℝ _ F).comp
      (mvfderiv I Φ x))).toLinearMap
  have hL : Function.Injective L := by
    intro γ γ' hγ
    ext w
    obtain ⟨v, hv⟩ := (Φ.bijective_mvfderiv (by simp) hx).2 (0, w)
    have := congr($hγ v)
    simpa [L, hv] using this
  let K : Submodule ℝ (F →L[ℝ] ℝ) := LinearMap.ker (θ (Φ x).2).toAlternatingMap.curryLeft
  have hker : LinearMap.ker (π x).toAlternatingMap.curryLeft = K.map L := by
    ext η
    exact mem_ker_curryLeft_iff.trans ((h.forall_apply_eq_zero_iff hx).trans
      (exists_congr fun γ ↦ and_congr_left' mem_ker_curryLeft_iff.symm))
  have hπ := π.finrank_ker_curryLeft_add_rank x
  have hθ : Module.finrank ℝ K + θ.rank (Φ x).2 = Module.finrank ℝ F :=
    θ.finrank_ker_curryLeft_add_rank (Φ x).2
  rw [hker, ← (Submodule.equivMapOfInjective L hL K).finrank_eq] at hπ
  omega

/-- The transverse bivector field vanishes at the transverse coordinate of a point of the chart
domain exactly when the rank of the bivector field there is twice the number of canonical pairs. -/
theorem apply_snd_eq_zero_iff [FiniteDimensional ℝ F] (h : IsSplittingChart π Φ θ) {x : M}
    (hx : x ∈ Φ.source) : θ (Φ x).2 = 0 ↔ π.rank x = 2 * Fintype.card ι := by
  rw [h.rank_eq hx, Nat.add_eq_left, rank_eq_zero_iff]

/-- **The regular case.** If the rank of the bivector field is twice the number of canonical pairs
on the whole domain of a splitting chart, the chart is a splitting chart with transverse bivector
field zero. -/
theorem zero_of_rank_eq [FiniteDimensional ℝ F] (h : IsSplittingChart π Φ θ)
    (hr : ∀ x ∈ Φ.source, π.rank x = 2 * Fintype.card ι) : IsSplittingChart π Φ 0 := by
  refine isSplittingChart_iff.2 fun x hx α β ↦ (h x hx α β).trans ?_
  simp [(h.apply_snd_eq_zero_iff hx).2 (hr x hx)]

end IsSplittingChart

end TauCeti.MultivectorField
