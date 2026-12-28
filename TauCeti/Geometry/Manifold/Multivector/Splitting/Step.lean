/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Multivector.Poisson.Basic
public import TauCeti.Geometry.Manifold.Multivector.Splitting.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.Flow.Straightening
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.RadialContraction
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Multivector.Splitting.Descent
import TauCeti.LinearAlgebra.Alternating.Basic
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.Topology.OpenPartialHomeomorph.Composition

/-!
# Splitting off a canonical pair from a Poisson bivector field

Let `π` be a Poisson bivector field on a manifold `M` and let `x` be an interior point with
`π x ≠ 0`. We construct coordinates `(p, q, y)` centred at `x` in which

`π = ∂_p ∧ ∂_q + θ(y)`

for a Poisson bivector field `θ` in the coordinates `y`. This is the step from which Weinstein's
splitting theorem follows by induction: as long as `θ` does not vanish at the origin, another
canonical pair can be split off from it.

The functions `p` and `q` are chosen with `{p, q} = 1` near `x`. Their Hamiltonian vector fields
commute by the Jacobi identity and are linearly independent, so they can be straightened
simultaneously. The bracket of two functions of `y` commutes with `p` and `q`, again by the Jacobi
identity, so it is a function of `y`; these brackets define `θ`.

## Main results

* `TauCeti.MultivectorField.exists_poissonBracket_eventuallyEq_one`: near an interior point where a
  bivector field does not vanish there are functions `p`, `q` with `{p, q} = 1`.
* `TauCeti.MultivectorField.IsPoisson.mlieBracket_sharp_eq_zero`: Hamiltonian vector fields of
  functions with locally constant bracket commute.
* `TauCeti.MultivectorField.IsPoisson.exists_isSplittingChart`: a canonical pair splits off from a
  Poisson bivector field near an interior point where it does not vanish.
* `TauCeti.MultivectorField.exists_isSplittingChart_zero_of_finrank_eq_two`: on a surface, a
  bivector field is `∂_p ∧ ∂_q` in suitable coordinates near such a point.

## References

* A. Weinstein, *The local structure of Poisson manifolds*, J. Differential Geom. 18 (1983),
  523–557, Theorem 2.1.
* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), Theorem 3.2.
-/

public section

noncomputable section

open Filter Manifold Set VectorField
open scoped ContDiff Topology

namespace TauCeti.MultivectorField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {π : MultivectorField I M 2} {x : M}

local notation "X[" π ", " f "]" => sharp π (mvfderivDerivation I M f)

/-! ### A canonical pair of functions -/

/-- The value of the Hamiltonian vector field `π♯df` at a critical point of `f` is zero. -/
private theorem sharp_mvfderivDerivation_apply_eq_zero {f : C^∞⟮I, M; ℝ⟯}
    (hf : mvfderiv I f x = 0) : X[π, f] x = 0 := by
  have : SeparatingDual ℝ (TangentSpace I x) := inferInstanceAs (SeparatingDual ℝ E)
  refine (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ) _).2 fun β ↦ ?_
  rw [apply_sharp_apply]
  exact (π x).map_coord_zero 0 (by simpa using hf)

variable [T2Space M]

/-- **A canonical pair near a point where the bivector field does not vanish.** If `π x ≠ 0` at an
interior point `x`, there are smooth functions `p`, `q` vanishing at `x` with `{p, q} = 1` near
`x`. -/
theorem exists_poissonBracket_eventuallyEq_one (hx : I.IsInteriorPoint x) (hπ : π x ≠ 0) :
    ∃ p q : C^∞⟮I, M; ℝ⟯, p x = 0 ∧ q x = 0 ∧ π.poissonBracket p q =ᶠ[𝓝 x] 1 := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  -- Some covectors at `x` pair to a nonzero value; let the first be the differential of `p`.
  obtain ⟨v, hv⟩ : ∃ v, π x v ≠ 0 := by
    by_contra! h
    exact hπ (ContinuousAlternatingMap.ext h)
  obtain ⟨p, hpx, hp⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) (v 0)
  have hX : X[π, p] x ≠ 0 := by
    intro h0
    have h := π.apply_sharp_apply (mvfderivDerivation I M p) x (v 1)
    rw [h0, map_zero, mvfderivDerivation_apply, hp] at h
    refine hv ((congrArg (π x) ?_).trans h.symm)
    ext i : 1
    fin_cases i <;> rfl
  -- Straighten `π♯dp` to a constant vector `u`, and let `q` be a linear coordinate with `q(u) = 1`.
  obtain ⟨Φ, u, hxΦ, hΦx, hu, hΦu⟩ := exists_partialDiffeomorph_mfderiv_eq_const (m := ⊤) (n := ∞)
    le_top (by simp) hx (X[π, p]).contMDiff.contMDiffOn univ_mem hX
  obtain ⟨T, hT⟩ : ∃ T : StrongDual ℝ E, T u = 1 := SeparatingDual.exists_eq_one hu
  obtain ⟨q, hq⟩ := (T.contMDiff.comp_contMDiffOn Φ.contMDiffOn).exists_contMDiffMap_eventuallyEq
    (Φ.open_source.mem_nhds hxΦ)
  refine ⟨p, q, hpx, by rw [hq.eq_of_nhds, Function.comp_apply, hΦx, map_zero], ?_⟩
  filter_upwards [hq.eventuallyEq_nhds, Φ.open_source.mem_nhds hxΦ] with y hqy hy
  rw [poissonBracket_apply_eq_mvfderiv_sharp, hqy.mvfderiv_eq,
    T.mvfderiv_comp_apply (Φ.mdifferentiableAt (by simp) hy),
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    hΦu y hy, hT, Pi.one_apply]

/-- If `{f, g}` is constant near `x`, the Hamiltonian vector fields of `f` and `g` have vanishing
Lie bracket at `x`. -/
theorem IsPoisson.mlieBracket_sharp_eq_zero (hπ : π.IsPoisson) {f g : C^∞⟮I, M; ℝ⟯} {c : ℝ}
    (h : π.poissonBracket f g =ᶠ[𝓝 x] fun _ ↦ c) : mlieBracket I X[π, f] X[π, g] x = 0 := by
  rw [← LieAlgebroid.tangent_bracket_apply, ← hπ.sharp_mvfderivDerivation_poissonBracket]
  exact sharp_mvfderivDerivation_apply_eq_zero (by rw [h.mvfderiv_eq, mvfderiv_const])

/-- By the Jacobi identity, a function that commutes with `f` and `g` near `x` commutes with
`{f, g}` at `x`. -/
private theorem IsPoisson.poissonBracket_poissonBracket_apply_eq_zero (hπ : π.IsPoisson)
    {c f g : C^∞⟮I, M; ℝ⟯} (hf : π.poissonBracket c f =ᶠ[𝓝 x] 0)
    (hg : π.poissonBracket c g =ᶠ[𝓝 x] 0) : π.poissonBracket c (π.poissonBracket f g) x = 0 := by
  have h0 (k : C^∞⟮I, M; ℝ⟯) {l : C^∞⟮I, M; ℝ⟯} (hl : l =ᶠ[𝓝 x] 0) :
      π.poissonBracket k l x = 0 := by
    rw [π.poissonBracket_apply_eq_of_eventuallyEq (f' := k) (g' := 0) .rfl hl,
      poissonBracket_zero_right, ContMDiffMap.coe_zero, Pi.zero_apply]
  have hg' : π.poissonBracket g c =ᶠ[𝓝 x] 0 := by
    filter_upwards [hg] with y hy
    rw [← poissonBracket_skew, ContMDiffMap.coe_neg, Pi.neg_apply, hy, Pi.zero_apply, neg_zero]
  have hJ := congr($(hπ.jacobi c f g) x)
  rwa [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_add, Pi.add_apply, h0 f hg', h0 g hf,
    add_zero, add_zero, ContMDiffMap.coe_zero, Pi.zero_apply] at hJ

/-! ### The flow box of a canonical pair -/

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A flow box of the functions `p`, `q` with `{p, q} = 1`: coordinates `(p, q, y)` in which the
functions `y` commute with `p` and `q`. -/
private structure IsFlowBox (π : MultivectorField I M 2) (p q : C^∞⟮I, M; ℝ⟯)
    (Φ : PartialDiffeomorph I 𝓘(ℝ, ((ι → ℝ) × (ι → ℝ)) × F) M (((ι → ℝ) × (ι → ℝ)) × F) ∞) :
    Prop where
  fst_apply : ∀ y ∈ Φ.source, (Φ y).1 = (fun _ ↦ p y, fun _ ↦ q y)
  bracket : ∀ y ∈ Φ.source, π.poissonBracket p q y = 1
  snd_left : ∀ y ∈ Φ.source, (mvfderiv I Φ y (X[π, p] y)).2 = 0
  snd_right : ∀ y ∈ Φ.source, (mvfderiv I Φ y (X[π, q] y)).2 = 0

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] in
/-- The derivative of the first two coordinates `(p, q)` of a flow box. -/
private theorem mvfderiv_pair (p q : C^∞⟮I, M; ℝ⟯) (y : M) (v : TangentSpace I y) :
    mvfderiv I (fun z ↦ ((fun _ ↦ p z, fun _ ↦ q z) : (ι → ℝ) × (ι → ℝ))) y v =
      (fun _ ↦ mvfderiv I p y v, fun _ ↦ mvfderiv I q y v) := by
  -- The function is `(p, q)` followed by the diagonal `ℝ → (ι → ℝ)` in each component.
  let D : ℝ →L[ℝ] ι → ℝ := .pi fun _ ↦ .id ℝ ℝ
  have hr (r : C^∞⟮I, M; ℝ⟯) : MDifferentiableAt I 𝓘(ℝ) r y :=
    r.contMDiff.mdifferentiableAt (by simp)
  refine (((D.mdifferentiableAt.comp y (hr p)).mvfderiv_prodMk_apply
    (D.mdifferentiableAt.comp y (hr q))) v).trans ?_
  rw [D.mvfderiv_comp_apply (hr p), D.mvfderiv_comp_apply (hr q)]
  rfl

namespace IsFlowBox

variable {p q : C^∞⟮I, M; ℝ⟯}
  {Φ : PartialDiffeomorph I 𝓘(ℝ, ((ι → ℝ) × (ι → ℝ)) × F) M (((ι → ℝ) × (ι → ℝ)) × F) ∞}

omit [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
private theorem mdifferentiableAt_snd {y : M} (hy : y ∈ Φ.source) :
    MDifferentiableAt I 𝓘(ℝ, F) (fun z ↦ (Φ z).2) y :=
  (ContinuousLinearMap.snd ℝ ((ι → ℝ) × (ι → ℝ)) F).mdifferentiableAt.comp y
    (Φ.mdifferentiableAt (by simp) hy)

omit [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
private theorem contMDiffOn_snd : ContMDiffOn I 𝓘(ℝ, F) ∞ (fun z ↦ (Φ z).2) Φ.source :=
  (ContinuousLinearMap.snd ℝ ((ι → ℝ) × (ι → ℝ)) F).contMDiff.comp_contMDiffOn Φ.contMDiffOn

omit [T2Space M] in
private theorem mvfderiv_fst (h : IsFlowBox π p q Φ) {y : M} (hy : y ∈ Φ.source)
    (v : TangentSpace I y) :
    (mvfderiv I Φ y v).1 = (fun _ ↦ mvfderiv I p y v, fun _ ↦ mvfderiv I q y v) := by
  have hev : (fun z ↦ (Φ z).1) =ᶠ[𝓝 y] fun z ↦ (fun _ ↦ p z, fun _ ↦ q z) :=
    eventuallyEq_of_mem (Φ.open_source.mem_nhds hy) h.fst_apply
  rw [← (Φ.mdifferentiableAt (by simp) hy).mvfderiv_fst_apply, hev.mvfderiv_eq, mvfderiv_pair]

omit [T2Space M] in
/-- In a flow box, `π♯dp = ∂_q`. -/
private theorem mvfderiv_left (h : IsFlowBox π p q Φ) {y : M} (hy : y ∈ Φ.source) :
    mvfderiv I Φ y (X[π, p] y) = ((0, fun _ ↦ 1), 0) := by
  refine Prod.ext ((h.mvfderiv_fst hy _).trans ?_) (h.snd_left y hy)
  rw [← poissonBracket_apply_eq_mvfderiv_sharp, ← poissonBracket_apply_eq_mvfderiv_sharp,
    h.bracket y hy, poissonBracket_self, ContMDiffMap.coe_zero, Pi.zero_apply]
  -- The constant function `0` is the zero of `ι → ℝ`.
  rfl

omit [T2Space M] in
/-- In a flow box, `π♯dq = -∂_p`. -/
private theorem mvfderiv_right (h : IsFlowBox π p q Φ) {y : M} (hy : y ∈ Φ.source) :
    mvfderiv I Φ y (X[π, q] y) = ((fun _ ↦ -1, 0), 0) := by
  refine Prod.ext ((h.mvfderiv_fst hy _).trans ?_) (h.snd_right y hy)
  rw [← poissonBracket_apply_eq_mvfderiv_sharp, ← poissonBracket_apply_eq_mvfderiv_sharp,
    ← poissonBracket_skew, ContMDiffMap.coe_neg, Pi.neg_apply, h.bracket y hy, poissonBracket_self,
    ContMDiffMap.coe_zero, Pi.zero_apply]
  -- The constant function `0` is the zero of `ι → ℝ`.
  rfl

end IsFlowBox

omit [T2Space M] in
/-- The derivatives of `p`, `q` along `π♯dp`, `π♯dq` where `{p, q} = 1`. -/
private theorem mvfderiv_sharp_of_poissonBracket_eq_one {p q : C^∞⟮I, M; ℝ⟯} {y : M}
    (h : π.poissonBracket p q y = 1) :
    mvfderiv I p y (X[π, p] y) = 0 ∧ mvfderiv I q y (X[π, p] y) = 1 ∧
      mvfderiv I p y (X[π, q] y) = -1 ∧ mvfderiv I q y (X[π, q] y) = 0 := by
  simp only [← poissonBracket_apply_eq_mvfderiv_sharp, ← poissonBracket_skew π q p,
    poissonBracket_self, ContMDiffMap.coe_neg, Pi.neg_apply, h, ContMDiffMap.coe_zero,
    Pi.zero_apply, and_self]

omit [T2Space M] in
/-- Where `{p, q} = 1`, a combination of `π♯dp` and `π♯dq` killed by `dp` and `dq` is trivial. -/
private theorem eq_zero_of_mvfderiv_combination_eq_zero {p q : C^∞⟮I, M; ℝ⟯} {y : M}
    (h : π.poissonBracket p q y = 1) {a b : ℝ}
    (hp : mvfderiv I p y (a • X[π, p] y + b • X[π, q] y) = 0)
    (hq : mvfderiv I q y (a • X[π, p] y + b • X[π, q] y) = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := mvfderiv_sharp_of_poissonBracket_eq_one h
  simp only [map_add, map_smul, h1, h2, h3, h4, smul_eq_mul] at hp hq
  constructor <;> linarith

/-- If `{p, q} = 1` near an interior point `x`, a chart near `x` maps the commuting fields `π♯dp`
and `π♯dq` to linearly independent constant vectors. -/
private theorem IsPoisson.exists_partialDiffeomorph_mvfderiv_sharp_eq (hπ : π.IsPoisson)
    (hx : I.IsInteriorPoint x) {p q : C^∞⟮I, M; ℝ⟯} (hpq : π.poissonBracket p q =ᶠ[𝓝 x] 1) :
    ∃ (Θ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (u : Fin 2 → E),
      x ∈ Θ.source ∧ Θ x = 0 ∧ LinearIndependent ℝ u ∧ ∀ y ∈ Θ.source,
        mvfderiv I Θ y (X[π, p] y) = u 0 ∧ mvfderiv I Θ y (X[π, q] y) = u 1 := by
  let V : Fin 2 → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ![X[π, p], X[π, q]]
  have hli : LinearIndependent ℝ fun i ↦ V i x := by
    have hV : (fun i ↦ V i x) = ![X[π, p] x, X[π, q] x] := by
      funext i
      fin_cases i <;> rfl
    rw [hV, LinearIndependent.pair_iff]
    exact fun a b hab ↦ eq_zero_of_mvfderiv_combination_eq_zero hpq.eq_of_nhds
      (by rw [hab, map_zero]) (by rw [hab, map_zero])
  have hcomm : ∀ᶠ y in 𝓝 x, mlieBracket I X[π, p] X[π, q] y = 0 :=
    hpq.eventuallyEq_nhds.mono fun y hy ↦ hπ.mlieBracket_sharp_eq_zero (c := 1) hy
  have hbr : Pairwise fun i j ↦ ∀ᶠ y in 𝓝 x, mlieBracket I (V i) (V j) y = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hcomm
    · exact hcomm.mono fun y hy ↦ by
        rw [mlieBracket_swap_apply]
        exact neg_eq_zero.2 hy
    · exact absurd rfl hij
  obtain ⟨Θ, u, hxΘ, hΘx, hu, hΘu⟩ :=
    exists_partialDiffeomorph_mfderiv_eq_const_of_eventually_mlieBracket_eq_zero (m := ⊤) (n := ∞)
      le_top (by simp) hx (V := fun i ↦ V i) (U := univ)
      (fun i ↦ (V i).contMDiff.contMDiffOn) univ_mem hli hbr
  have hΘV {y : M} (hy : y ∈ Θ.source) (i : Fin 2) : mvfderiv I Θ y (V i y) = u i := by
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
      hΘu y hy]
  exact ⟨Θ, u, hxΘ, hΘx, hu, fun y hy ↦ ⟨hΘV hy 0, hΘV hy 1⟩⟩

omit [FiniteDimensional ℝ E] in
/-- A subspace of complementary dimension to `F` is the kernel of a linear map onto `F`. -/
private theorem exists_continuousLinearMap_ker_eq [FiniteDimensional ℝ E]
    (W : Submodule ℝ E) (h : Module.finrank ℝ F + Module.finrank ℝ W = Module.finrank ℝ E) :
    ∃ S : E →L[ℝ] F, S.ker = W := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ F) with h0 | h0
  · have hW : W = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    exact ⟨0, by simp [hW]⟩
  have : FiniteDimensional ℝ F := .of_finrank_pos h0
  have h' := W.finrank_quotient_add_finrank
  let A : (E ⧸ W) ≃ₗ[ℝ] F := LinearEquiv.ofFinrankEq _ _ (by omega)
  refine ⟨LinearMap.toContinuousLinearMap (A.toLinearMap ∘ₗ W.mkQ), ?_⟩
  ext v
  simp

omit [T2Space M] [Fintype ι] in
/-- The map `(p, q, S ∘ Θ)` has injective differential where `{p, q} = 1`, if `Θ` maps `π♯dp`,
`π♯dq` to vectors spanning the kernel of `S`. -/
private theorem injective_mvfderiv_flowBox [Nonempty ι] {p q : C^∞⟮I, M; ℝ⟯}
    (hpq : π.poissonBracket p q x = 1) {Θ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞} {u : Fin 2 → E}
    {S : E →L[ℝ] F} (hS : S.ker = Submodule.span ℝ (range u)) (hx : x ∈ Θ.source)
    (hu : mvfderiv I Θ x (X[π, p] x) = u 0 ∧ mvfderiv I Θ x (X[π, q] x) = u 1)
    {L : TangentSpace I x →L[ℝ] ((ι → ℝ) × (ι → ℝ)) × F}
    (hL : ∀ v, L v = ((fun _ ↦ mvfderiv I p x v, fun _ ↦ mvfderiv I q x v),
      S (mvfderiv I Θ x v))) : Function.Injective L := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [hL, Prod.mk_eq_zero, Prod.mk_eq_zero] at hv
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hvp : mvfderiv I p x v = 0 := congrFun hv.1.1 i
  have hvq : mvfderiv I q x v = 0 := congrFun hv.1.2 i
  have hvS : mvfderiv I Θ x v ∈ S.ker := hv.2
  rw [hS, Submodule.mem_span_range_iff_exists_fun] at hvS
  obtain ⟨c, hc⟩ := hvS
  have hvc : v = c 0 • X[π, p] x + c 1 • X[π, q] x := by
    refine (Θ.bijective_mvfderiv (by simp) hx).1 ?_
    rw [← hc, Fin.sum_univ_two, map_add, map_smul, map_smul, hu.1, hu.2]
  rw [hvc] at hvp hvq
  obtain ⟨h0, h1⟩ := eq_zero_of_mvfderiv_combination_eq_zero hpq hvp hvq
  rw [hvc, h0, h1, zero_smul, zero_smul, add_zero]

/-- **The flow box of a canonical pair.** If `p`, `q` vanish at an interior point `x` and
`{p, q} = 1` near `x`, they are the first two coordinates of a chart near `x` in which the other
coordinates commute with `p` and `q`. -/
private theorem IsPoisson.exists_isFlowBox [Unique ι] [FiniteDimensional ℝ F] (hπ : π.IsPoisson)
    (hx : I.IsInteriorPoint x) {p q : C^∞⟮I, M; ℝ⟯} (hp : p x = 0) (hq : q x = 0)
    (hpq : π.poissonBracket p q =ᶠ[𝓝 x] 1)
    (hF : Module.finrank ℝ F + 2 = Module.finrank ℝ E) :
    ∃ Φ : PartialDiffeomorph I 𝓘(ℝ, ((ι → ℝ) × (ι → ℝ)) × F) M (((ι → ℝ) × (ι → ℝ)) × F) ∞,
      x ∈ Φ.source ∧ Φ x = 0 ∧ IsFlowBox π p q Φ := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨Θ, u, hxΘ, hΘx, hu, hΘu⟩ := hπ.exists_partialDiffeomorph_mvfderiv_sharp_eq hx hpq
  -- The other coordinates are the straightened ones modulo `u 0`, `u 1`.
  obtain ⟨S, hS⟩ := exists_continuousLinearMap_ker_eq (F := F) (Submodule.span ℝ (range u))
    (by rw [finrank_span_eq_card hu, Fintype.card_fin, hF])
  have hSu (i : Fin 2) : S (u i) = 0 :=
    LinearMap.mem_ker.1 (hS ▸ Submodule.subset_span (mem_range_self i) : u i ∈ S.ker)
  let κ : M → ((ι → ℝ) × (ι → ℝ)) × F := fun y ↦ ((fun _ ↦ p y, fun _ ↦ q y), S (Θ y))
  have hpair : ContMDiff I 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) ∞
      fun z ↦ ((fun _ ↦ p z, fun _ ↦ q z) : (ι → ℝ) × (ι → ℝ)) :=
    (contMDiff_pi_module_iff.2 fun _ ↦ p.contMDiff).prodMk_space
      (contMDiff_pi_module_iff.2 fun _ ↦ q.contMDiff)
  have hκ : ContMDiffOn I 𝓘(ℝ, ((ι → ℝ) × (ι → ℝ)) × F) ∞ κ Θ.source :=
    hpair.contMDiffOn.prodMk_space (S.contMDiff.comp_contMDiffOn Θ.contMDiffOn)
  have hκd {y : M} (hy : y ∈ Θ.source) (v : TangentSpace I y) : mvfderiv I κ y v =
      ((fun _ ↦ mvfderiv I p y v, fun _ ↦ mvfderiv I q y v), S (mvfderiv I Θ y v)) := by
    have hΘd := Θ.mdifferentiableAt (by simp) hy
    rw [← mvfderiv_pair, ← S.mvfderiv_comp_apply hΘd]
    exact (hpair.mdifferentiableAt (by simp)).mvfderiv_prodMk_apply
      (S.mdifferentiableAt.comp y hΘd) v
  have hloc := isLocalDiffeomorphAt_of_injective_mfderiv hκ Θ.open_source hxΘ hx (by simp)
    (injective_mvfderiv_iff.1 <|
      injective_mvfderiv_flowBox hpq.eq_of_nhds hS hxΘ (hΘu x hxΘ) (hκd hxΘ))
    (by simp [Module.finrank_prod, ← hF]; omega)
  obtain ⟨Φ, hxΦ, hΦs, hΦκ⟩ := hloc.exists_partialDiffeomorph_eqOn
    (Filter.inter_mem (Θ.open_source.mem_nhds hxΘ) hpq)
  have hΦd {y : M} (hy : y ∈ Φ.source) (v : TangentSpace I y) :
      (mvfderiv I Φ y v).2 = S (mvfderiv I Θ y v) := by
    rw [(eventuallyEq_of_mem (Φ.open_source.mem_nhds hy) fun z hz ↦ (hΦκ hz).symm).mvfderiv_eq,
      hκd (hΦs hy).1]
  refine ⟨Φ, hxΦ, ?_, fun y hy ↦ by rw [← hΦκ hy], fun y hy ↦ (hΦs hy).2, fun y hy ↦ ?_,
    fun y hy ↦ ?_⟩
  · rw [← hΦκ hxΦ]
    simp only [κ, hp, hq, hΘx, map_zero]
    -- The constant function `0` is the zero of `ι → ℝ`.
    rfl
  · rw [hΦd hy]
    exact (congrArg S (hΘu y (hΦs hy).1).1).trans (hSu 0)
  · rw [hΦd hy]
    exact (congrArg S (hΘu y (hΦs hy).1).2).trans (hSu 1)

namespace IsFlowBox

variable {p q : C^∞⟮I, M; ℝ⟯}
  {Φ : PartialDiffeomorph I 𝓘(ℝ, ((ι → ℝ) × (ι → ℝ)) × F) M (((ι → ℝ) × (ι → ℝ)) × F) ∞}

omit [T2Space M] in
/-- A flow box can be chosen with target the product of a ball in the `(p, q)`-plane and the whole
of `F`. -/
private theorem exists_target_eq [FiniteDimensional ℝ F] (h : IsFlowBox π p q Φ)
    (hx : x ∈ Φ.source) (hΦx : Φ x = 0) :
    ∃ (Ψ : PartialDiffeomorph I 𝓘(ℝ, ((ι → ℝ) × (ι → ℝ)) × F) M (((ι → ℝ) × (ι → ℝ)) × F) ∞)
      (r : ℝ), 0 < r ∧ x ∈ Ψ.source ∧ Ψ x = 0 ∧ Ψ.target = Metric.ball 0 r ×ˢ univ ∧
        IsFlowBox π p q Ψ := by
  obtain ⟨Ψ, ρ, r, hr, hxΨ, hΨΦ, hΨt, hρ, hΨ⟩ := Φ.exists_target_eq_ball_prod_univ le_rfl hx
  have hd {y : M} (hy : y ∈ Ψ.source) (v : TangentSpace I y) (hv : (mvfderiv I Φ y v).2 = 0) :
      (mvfderiv I Ψ y v).2 = 0 := by
    have hΦd := Φ.mdifferentiableAt (by simp) (hΨΦ hy)
    have hρd : DifferentiableAt ℝ ρ (Φ y).2 :=
      mdifferentiableAt_iff_differentiableAt.1 (ρ.mdifferentiableAt (by simp) (hΨ y hy).1)
    have hsnd : (fun z ↦ (Ψ z).2) =ᶠ[𝓝 y] ρ ∘ fun z ↦ (Φ z).2 :=
      eventuallyEq_of_mem (Ψ.open_source.mem_nhds hy) fun z hz ↦ congrArg Prod.snd (hΨ z hz).2
    rw [← (Ψ.mdifferentiableAt (by simp) hy).mvfderiv_snd_apply, hsnd.mvfderiv_eq,
      mvfderiv_comp_apply_of_differentiableAt (g := fun z ↦ (Φ z).2) hρd
        (mdifferentiableAt_snd (hΨΦ hy)), hΦd.mvfderiv_snd_apply, hv, map_zero]
  refine ⟨Ψ, r, hr, hxΨ, ?_, by rw [hΨt, hΦx]; rfl, fun y hy ↦ ?_,
    fun y hy ↦ h.bracket y (hΨΦ hy), fun y hy ↦ hd hy _ (h.snd_left y (hΨΦ hy)),
    fun y hy ↦ hd hy _ (h.snd_right y (hΨΦ hy))⟩
  · rw [(hΨ x hxΨ).2, hρ, hΦx]
  · rw [(hΨ y hy).2]
    exact h.fst_apply y (hΨΦ hy)

omit [T2Space M] in
/-- In a flow box, the functions of the coordinate `y` commute with `p` and with `q`. -/
private theorem poissonBracket_eventuallyEq_zero (h : IsFlowBox π p q Φ) {y : M}
    (hy : y ∈ Φ.source) {f : C^∞⟮𝓘(ℝ, F), F; ℝ⟯} {A : C^∞⟮I, M; ℝ⟯}
    (hA : A =ᶠ[𝓝 y] f ∘ fun z ↦ (Φ z).2) :
    π.poissonBracket p A =ᶠ[𝓝 y] 0 ∧ π.poissonBracket q A =ᶠ[𝓝 y] 0 := by
  have hd {z : M} (hz : z ∈ Φ.source) (hAz : A =ᶠ[𝓝 z] f ∘ fun z ↦ (Φ z).2)
      {v : TangentSpace I z} (hv : (mvfderiv I Φ z v).2 = 0) : mvfderiv I A z v = 0 := by
    have hΦd := Φ.mdifferentiableAt (by simp) hz
    rw [hAz.mvfderiv_eq, mvfderiv_comp_apply_of_differentiableAt
      (f.contMDiff.contDiff.differentiable (by simp) _) (mdifferentiableAt_snd hz),
      hΦd.mvfderiv_snd_apply, hv, map_zero]
  constructor
  all_goals
    filter_upwards [hA.eventuallyEq_nhds, Φ.open_source.mem_nhds hy] with z hAz hz
    rw [poissonBracket_apply_eq_mvfderiv_sharp]
  · exact hd hz hAz (h.snd_left z hz)
  · exact hd hz hAz (h.snd_right z hz)

/-- In a flow box of a Poisson bivector field, the bracket of two functions of the coordinate `y`
has zero derivative in the directions of `p` and `q`. -/
private theorem fderiv_poissonBracket_comp_symm [Unique ι] (h : IsFlowBox π p q Φ)
    (hπ : π.IsPoisson) {y : M} (hy : y ∈ Φ.source) {f g : C^∞⟮𝓘(ℝ, F), F; ℝ⟯}
    {A B : C^∞⟮I, M; ℝ⟯} (hA : A =ᶠ[𝓝 y] f ∘ fun z ↦ (Φ z).2)
    (hB : B =ᶠ[𝓝 y] g ∘ fun z ↦ (Φ z).2) (a : (ι → ℝ) × (ι → ℝ)) :
    fderiv ℝ (π.poissonBracket A B ∘ Φ.symm) (Φ y) (a, 0) = 0 := by
  obtain ⟨hpA, hqA⟩ := h.poissonBracket_eventuallyEq_zero hy hA
  obtain ⟨hpB, hqB⟩ := h.poissonBracket_eventuallyEq_zero hy hB
  have hK : MDifferentiableAt I 𝓘(ℝ) (π.poissonBracket A B) y :=
    (π.poissonBracket A B).contMDiff.mdifferentiableAt (by simp)
  -- `∂_p` and `∂_q` are the images of `-π♯dq` and `π♯dp`.
  have hv : mvfderiv I Φ y (a.2 default • X[π, p] y - a.1 default • X[π, q] y) = (a, 0) := by
    rw [map_sub, map_smul, map_smul, h.mvfderiv_left hy, h.mvfderiv_right hy]
    ext i <;> simp [Unique.eq_default]
  have hev : π.poissonBracket A B =ᶠ[𝓝 y] (π.poissonBracket A B ∘ Φ.symm) ∘ Φ :=
    Φ.toOpenPartialHomeomorph.eventuallyEq_comp_symm_comp hy
  have hKd : DifferentiableAt ℝ (π.poissonBracket A B ∘ Φ.symm) (Φ y) :=
    mdifferentiableAt_iff_differentiableAt.1 (Φ.mdifferentiableAt_comp_symm (by simp) hy hK)
  rw [← hv, ← mvfderiv_comp_apply_of_differentiableAt hKd (Φ.mdifferentiableAt (by simp) hy),
    ← hev.mvfderiv_eq, map_sub, map_smul, map_smul, ← poissonBracket_apply_eq_mvfderiv_sharp,
    ← poissonBracket_apply_eq_mvfderiv_sharp,
    hπ.poissonBracket_poissonBracket_apply_eq_zero hpA hpB,
    hπ.poissonBracket_poissonBracket_apply_eq_zero hqA hqB, smul_zero, smul_zero, sub_zero]

/-- In a flow box of a Poisson bivector field, the bracket of two functions of the coordinate `y`
has zero derivative along the slices on which `y` is constant. -/
private theorem hasFDerivAt_apply_mvfderiv_comp_symm [Unique ι] (h : IsFlowBox π p q Φ)
    (hπ : π.IsPoisson) (f g : C^∞⟮𝓘(ℝ, F), F; ℝ⟯) {a : (ι → ℝ) × (ι → ℝ)} {w : F}
    (hat : (a, w) ∈ Φ.target) :
    HasFDerivAt (fun a ↦ π (Φ.symm (a, w))
      ![mvfderiv I (f ∘ fun z ↦ (Φ z).2) (Φ.symm (a, w)),
        mvfderiv I (g ∘ fun z ↦ (Φ z).2) (Φ.symm (a, w))])
      (0 : (ι → ℝ) × (ι → ℝ) →L[ℝ] ℝ) a := by
  have hs : Φ.symm (a, w) ∈ Φ.source := Φ.map_target hat
  have hΦs : Φ (Φ.symm (a, w)) = (a, w) := Φ.right_inv hat
  obtain ⟨A, hA⟩ := (f.contMDiff.comp_contMDiffOn contMDiffOn_snd).exists_contMDiffMap_eventuallyEq
    (Φ.open_source.mem_nhds hs)
  obtain ⟨B, hB⟩ := (g.contMDiff.comp_contMDiffOn contMDiffOn_snd).exists_contMDiffMap_eventuallyEq
    (Φ.open_source.mem_nhds hs)
  have hK : DifferentiableAt ℝ (π.poissonBracket A B ∘ Φ.symm) (a, w) := by
    have := Φ.mdifferentiableAt_comp_symm (by simp) hs
      ((π.poissonBracket A B).contMDiff.mdifferentiableAt (by simp))
    rw [hΦs] at this
    exact mdifferentiableAt_iff_differentiableAt.1 this
  have hc := hK.hasFDerivAt.comp a (hasFDerivAt_prodMk_left a w)
  have h0 : (fderiv ℝ (π.poissonBracket A B ∘ Φ.symm) (a, w)).comp
      (.inl ℝ ((ι → ℝ) × (ι → ℝ)) F) = 0 := by
    refine ContinuousLinearMap.ext fun b ↦ ?_
    have := h.fderiv_poissonBracket_comp_symm hπ hs hA hB b
    rw [hΦs] at this
    simpa using this
  rw [h0] at hc
  refine hc.congr_of_eventuallyEq ?_
  have hcont : ContinuousAt (fun a ↦ Φ.symm (a, w)) a :=
    (Φ.symm.contMDiffOn.continuousOn.continuousAt (Φ.open_target.mem_nhds hat)).comp
      (f := fun a ↦ (a, w)) (by fun_prop)
  filter_upwards [hcont.eventually hA.eventuallyEq_nhds, hcont.eventually hB.eventuallyEq_nhds]
    with t hAt hBt
  exact π.apply_mvfderiv_eq_poissonBracket_apply hAt hBt

/-- In a flow box of a Poisson bivector field whose target is the product of a ball and `F`, the
bracket of two functions of the coordinate `y` is a function of `y`. -/
private theorem apply_mvfderiv_eq_of_snd_eq [Unique ι] (h : IsFlowBox π p q Φ)
    (hπ : π.IsPoisson) {r : ℝ} (hΦ : Φ.target = Metric.ball 0 r ×ˢ univ)
    (f g : C^∞⟮𝓘(ℝ, F), F; ℝ⟯) {y z : M} (hy : y ∈ Φ.source) (hz : z ∈ Φ.source)
    (hyz : (Φ y).2 = (Φ z).2) :
    π y ![mvfderiv I (f ∘ fun z ↦ (Φ z).2) y, mvfderiv I (g ∘ fun z ↦ (Φ z).2) y] =
      π z ![mvfderiv I (f ∘ fun z ↦ (Φ z).2) z, mvfderiv I (g ∘ fun z ↦ (Φ z).2) z] := by
  let k : M → ℝ := fun t ↦
    π t ![mvfderiv I (f ∘ fun z ↦ (Φ z).2) t, mvfderiv I (g ∘ fun z ↦ (Φ z).2) t]
  let w := (Φ y).2
  have hder (a : (ι → ℝ) × (ι → ℝ)) (ha : a ∈ Metric.ball 0 r) :=
    h.hasFDerivAt_apply_mvfderiv_comp_symm hπ f g (w := w)
      (hΦ ▸ ⟨ha, mem_univ w⟩ : (a, w) ∈ Φ.target)
  have hmem {t : M} (ht : t ∈ Φ.source) : (Φ t).1 ∈ Metric.ball (0 : (ι → ℝ) × (ι → ℝ)) r :=
    (hΦ ▸ Φ.map_source ht : Φ t ∈ Metric.ball 0 r ×ˢ univ).1
  have hconst := Metric.isOpen_ball.is_const_of_fderiv_eq_zero
    (convex_ball (0 : (ι → ℝ) × (ι → ℝ)) r).isPreconnected
    (fun a ha ↦ (hder a ha).differentiableAt.differentiableWithinAt)
    (fun a ha ↦ (hder a ha).fderiv) (hmem hy) (hmem hz)
  have hback {t : M} (ht : t ∈ Φ.source) (htw : (Φ t).2 = w) : Φ.symm ((Φ t).1, w) = t := by
    rw [← htw]
    exact Φ.left_inv ht
  exact (congrArg k (hback hy rfl)).symm.trans (hconst.trans (congrArg k (hback hz hyz.symm)))

omit [T2Space M] in
/-- In a flow box, a covector of the model space pulls back to a combination of `dp`, `dq` and the
differential of its restriction to `F`. -/
private theorem comp_mvfderiv_eq [Unique ι] [DecidableEq ι] (h : IsFlowBox π p q Φ) {y : M}
    (hy : y ∈ Φ.source) (γ : ((ι → ℝ) × (ι → ℝ)) × F →L[ℝ] ℝ) :
    γ.comp (mvfderiv I Φ y) = γ ((Pi.single default 1, 0), 0) • mvfderiv I p y +
      γ ((0, Pi.single default 1), 0) • mvfderiv I q y +
      mvfderiv I (γ.comp (.inr ℝ _ F) ∘ fun z ↦ (Φ z).2) y := by
  ext v
  have hv : mvfderiv I Φ y v = mvfderiv I p y v • ((Pi.single default 1, 0), 0) +
      mvfderiv I q y v • ((0, Pi.single default 1), 0) +
      ContinuousLinearMap.inr ℝ _ F (mvfderiv I Φ y v).2 := by
    refine Prod.ext ((h.mvfderiv_fst hy v).trans ?_) (by simp)
    ext i <;> simp [Unique.eq_default i]
  have hγv : mvfderiv I (γ.comp (.inr ℝ _ F) ∘ fun z ↦ (Φ z).2) y v =
      γ (ContinuousLinearMap.inr ℝ _ F (mvfderiv I Φ y v).2) := by
    rw [ContinuousLinearMap.mvfderiv_comp_apply _ (mdifferentiableAt_snd hy),
      (Φ.mdifferentiableAt (by simp) hy).mvfderiv_snd_apply, ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.comp_apply, hv, map_add, map_add, map_smul, map_smul, add_apply,
    add_apply, smul_apply, smul_apply, hγv, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_comm (mvfderiv I p y v), mul_comm (mvfderiv I q y v)]

end IsFlowBox

/-! ### The splitting -/

/-- An alternating form of two arguments on combinations of a canonical pair `P`, `Q` and vectors
orthogonal to it. -/
private theorem map_pair_eq {W : Type*} [AddCommGroup W] [Module ℝ W] (ω₀ : W [⋀^Fin 2]→ₗ[ℝ] ℝ)
    {P Q A B : W} (hPQ : ω₀ ![P, Q] = 1) (hPA : ω₀ ![P, A] = 0) (hPB : ω₀ ![P, B] = 0)
    (hQA : ω₀ ![Q, A] = 0) (hQB : ω₀ ![Q, B] = 0) (a₁ a₂ b₁ b₂ : ℝ) :
    ω₀ ![a₁ • P + a₂ • Q + A, b₁ • P + b₂ • Q + B] = a₁ * b₂ - a₂ * b₁ + ω₀ ![A, B] := by
  simp only [AlternatingMap.map_vecCons_add, AlternatingMap.map_vecCons_smul,
    AlternatingMap.map_vecCons_add_right, AlternatingMap.map_vecCons_smul_right,
    AlternatingMap.map_vecCons_self, ω₀.map_vecCons_swap Q P, ω₀.map_vecCons_swap A P,
    ω₀.map_vecCons_swap A Q, hPQ, hPA, hPB, hQA, hQB, smul_eq_mul]
  ring

/-- A flow box of a bivector field that induces `θ` on the functions of the coordinate `y` is a
splitting chart with transverse part `θ`. -/
private theorem IsFlowBox.isSplittingChart [Unique ι] [DecidableEq ι]
    {p q : C^∞⟮I, M; ℝ⟯}
    {Φ : PartialDiffeomorph I 𝓘(ℝ, ((ι → ℝ) × (ι → ℝ)) × F) M (((ι → ℝ) × (ι → ℝ)) × F) ∞}
    (hΦ : IsFlowBox π p q Φ) {θ : MultivectorField 𝓘(ℝ, F) F 2}
    (hθ : ∀ f g : C^∞⟮𝓘(ℝ, F), F; ℝ⟯, ∀ x ∈ Φ.source, θ.poissonBracket f g (Φ x).2 =
      π x ![mvfderiv I (f ∘ fun z ↦ (Φ z).2) x, mvfderiv I (g ∘ fun z ↦ (Φ z).2) x]) :
    IsSplittingChart π Φ θ := by
  refine isSplittingChart_iff.2 fun y hy α β ↦ ?_
  -- The restriction of a covector of the model space to `F`, as a linear function on `F`.
  let ℓ (γ : ((ι → ℝ) × (ι → ℝ)) × F →L[ℝ] ℝ) : C^∞⟮𝓘(ℝ, F), F; ℝ⟯ :=
    .ofContDiff _ (γ.comp (.inr ℝ _ F)).contDiff
  have hℓ (γ : ((ι → ℝ) × (ι → ℝ)) × F →L[ℝ] ℝ) (w : F) :
      mvfderiv 𝓘(ℝ, F) (ℓ γ) w = γ.comp (.inr ℝ _ F) :=
    ContinuousLinearMap.ext fun u ↦ (mvfderiv_eq_fderiv_apply _ w u).trans (by
      rw [ContMDiffMap.coe_ofContDiff, ContinuousLinearMap.fderiv]
      -- `u` is a tangent vector of `F` on both sides, read on the model space.
      rfl)
  have hzero (γ : ((ι → ℝ) × (ι → ℝ)) × F →L[ℝ] ℝ) :
      π y ![mvfderiv I p y, mvfderiv I (ℓ γ ∘ fun z ↦ (Φ z).2) y] = 0 ∧
        π y ![mvfderiv I q y, mvfderiv I (ℓ γ ∘ fun z ↦ (Φ z).2) y] = 0 := by
    obtain ⟨A, hA⟩ := ((ℓ γ).contMDiff.comp_contMDiffOn
      IsFlowBox.contMDiffOn_snd).exists_contMDiffMap_eventuallyEq (Φ.open_source.mem_nhds hy)
    obtain ⟨h1, h2⟩ := hΦ.poissonBracket_eventuallyEq_zero hy hA
    exact ⟨(π.apply_mvfderiv_eq_poissonBracket_apply .rfl hA).trans h1.eq_of_nhds,
      (π.apply_mvfderiv_eq_poissonBracket_apply .rfl hA).trans h2.eq_of_nhds⟩
  have hθy : π y ![mvfderiv I (ℓ α ∘ fun z ↦ (Φ z).2) y, mvfderiv I (ℓ β ∘ fun z ↦ (Φ z).2) y] =
      θ (Φ y).2 ![α.comp (.inr ℝ _ F), β.comp (.inr ℝ _ F)] := by
    rw [← hθ _ _ y hy, poissonBracket_apply, hℓ, hℓ]
    -- The covectors are those of `F`, read on its tangent space.
    rfl
  have hcoe (γ : ((ι → ℝ) × (ι → ℝ)) × F →L[ℝ] ℝ) : ⇑(ℓ γ) = γ.comp (.inr ℝ _ F) :=
    ContMDiffMap.coe_ofContDiff _ _
  rw [hΦ.comp_mvfderiv_eq hy α, hΦ.comp_mvfderiv_eq hy β, Fintype.sum_unique, ← hcoe, ← hcoe]
  exact (map_pair_eq (π y).toAlternatingMap
    ((π.poissonBracket_apply p q y).symm.trans (hΦ.bracket y hy)) (hzero α).1 (hzero β).1
    (hzero α).2 (hzero β).2 _ _ _ _).trans (congrArg (_ + ·) hθy)

/-- **Splitting off a canonical pair.** Let `π` be a Poisson bivector field on a manifold modelled
on `E`, and let `x` be an interior point with `π x ≠ 0`. If `F` is a vector space of dimension
`dim E - 2`, there are coordinates `(p, q, y)` centred at `x`, with `y` in `F`, and a Poisson
bivector field `θ` on `F` such that `π = ∂_p ∧ ∂_q + θ(y)` in these coordinates. The index type `ι`
has one element, so that `p` and `q` are the families of coordinates of
`TauCeti.MultivectorField.IsSplittingChart`. -/
theorem IsPoisson.exists_isSplittingChart [Unique ι] [DecidableEq ι] [FiniteDimensional ℝ F]
    (hπ : π.IsPoisson) (hx : I.IsInteriorPoint x) (hπx : π x ≠ 0)
    (hF : Module.finrank ℝ F + 2 = Module.finrank ℝ E) :
    ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, ((ι → ℝ) × (ι → ℝ)) × F) M (((ι → ℝ) × (ι → ℝ)) × F) ∞)
      (θ : MultivectorField 𝓘(ℝ, F) F 2),
      x ∈ Φ.source ∧ Φ x = 0 ∧ θ.IsPoisson ∧ IsSplittingChart π Φ θ := by
  obtain ⟨p, q, hp, hq, hpq⟩ := exists_poissonBracket_eventuallyEq_one hx hπx
  obtain ⟨Φ₀, hxΦ₀, hΦ₀x, hΦ₀⟩ := hπ.exists_isFlowBox (ι := ι) (F := F) hx hp hq hpq hF
  obtain ⟨Φ, r, hr, hxΦ, hΦx, hΦt, hΦ⟩ := hΦ₀.exists_target_eq hxΦ₀ hΦ₀x
  have hmem (w : F) : ((0 : (ι → ℝ) × (ι → ℝ)), w) ∈ Φ.target :=
    hΦt ▸ ⟨Metric.mem_ball_self hr, mem_univ w⟩
  have hs (w : F) : (Φ (Φ.symm (0, w))).2 = w := congrArg Prod.snd (Φ.right_inv (hmem w))
  obtain ⟨θ, hθ, -⟩ := π.existsUnique_poissonBracket_apply_eq_apply_mvfderiv_comp
    IsFlowBox.contMDiffOn_snd Φ.open_source (s := fun w ↦ Φ.symm (0, w))
    (Φ.symm.contMDiffOn.comp_contMDiff (contMDiff_const.prodMk_space contMDiff_id) hmem)
    (fun w ↦ Φ.map_target (hmem w)) hs
    fun f g y hy z hz hyz ↦ hΦ.apply_mvfderiv_eq_of_snd_eq hπ hΦt f g hy hz hyz
  exact ⟨Φ, θ, hxΦ, hΦx, hπ.of_poissonBracket_apply_eq_apply_mvfderiv_comp
    IsFlowBox.contMDiffOn_snd Φ.open_source (fun w _ ↦ ⟨_, Φ.map_target (hmem w), hs w⟩) hθ,
    hΦ.isSplittingChart hθ⟩

omit [FiniteDimensional ℝ E] in
/-- **The nonvanishing case on a surface.** Near an interior point `x` with `π x ≠ 0` of a
two-dimensional manifold, a bivector field `π` is `∂_p ∧ ∂_q` in coordinates `(p, q)` centred at
`x`. Here `F` is the zero space, and `π` is Poisson for dimension reasons. -/
theorem exists_isSplittingChart_zero_of_finrank_eq_two [Unique ι] [DecidableEq ι] [Subsingleton F]
    (hx : I.IsInteriorPoint x) (hπx : π x ≠ 0) (hE : Module.finrank ℝ E = 2) :
    ∃ Φ : PartialDiffeomorph I 𝓘(ℝ, ((ι → ℝ) × (ι → ℝ)) × F) M (((ι → ℝ) × (ι → ℝ)) × F) ∞,
      x ∈ Φ.source ∧ Φ x = 0 ∧ IsSplittingChart π Φ 0 := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have hF : Module.finrank ℝ F = 0 := Module.finrank_zero_of_subsingleton
  obtain ⟨Φ, θ, hxΦ, hΦx, -, hΦ⟩ := (π.isPoisson_of_finrank_le_two hE.le).exists_isSplittingChart
    (ι := ι) (F := F) hx hπx (by rw [hF, hE])
  exact ⟨Φ, hxΦ, hΦx, θ.eq_zero_of_finrank_lt (by rw [hF]; simp) ▸ hΦ⟩

end TauCeti.MultivectorField
