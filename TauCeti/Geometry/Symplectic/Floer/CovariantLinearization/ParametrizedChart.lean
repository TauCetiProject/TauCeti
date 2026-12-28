/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.ContMDiff.PartialDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.LinearFamily
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The Floer operator in charts pulled back from a compact family

Let `σ` be a nondegenerate two-form on a manifold `M`. In a family of charts `Φ z : W → M`,
parametrized by the points `z` of the plane, the Floer equation of the data `(J, K_s, K_t)` for the
map `z ↦ Φ z (ξ z)` has the coefficients

* `A(z, y) = (dΦ_z(y))⁻¹ ∘ J(z, Φ z y) ∘ dΦ_z(y)`, the endomorphisms `J` in the chart, and
* `G(z, y) = (dΦ_z(y))⁻¹ (∂_s Φ - X_{K_s} + J (∂_t Φ - X_{K_t}))(z)`, the Floer operator of the map
  `w ↦ Φ w y`, in the chart.

Their derivatives in `y` are bounded over a compact set of `z`, but the domains of the Floer
equation are not compact. The bounds hold over sets of `z` which are not compact when the family is
pulled back from a family `Ψ : N → W → M` over a manifold `N`: if `Φ w = Ψ (c w)` near `z`, for a
map `c` into `N`, and the data are pulled back from data on `N` too, then `A(z, y)` and `G(z, y)`
depend on `z` only through the point `c z` and the two tangent vectors `∂_s c`, `∂_t c` of `N`, and
on these linearly, as

`G(z, y) = (dΨ(y))⁻¹ (B(∂_s c, y) + j B(∂_t c, y))` with `B(ζ, y) = dΨ(ζ) - X_{κ(ζ)}`.

So the bounds hold with one constant for all maps `c` whose tangent vectors, possibly rescaled by a
number `r`, lie in a given compact subset of `TN`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_iteratedFDeriv_chart_le`). On a
cylindrical end this applies to the maps `c = (t, u)` into `ℝ × M`.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_iteratedFDeriv_chart_le`: the uniform
  bounds.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition, AMS
  (2012), Section 3.5, on the uniform quadratic estimates for the operator in exponential charts.
-/

public section

noncomputable section

open Bundle Filter Function Manifold Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
  {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

section Regularity

variable [IsManifold I 1 M] [IsManifold IN 1 N] {Ψ : N → W → M} {m : ℕ}

/-- The differential of a family on a field with a component along the parameter and a component
along the fibre. -/
private theorem contMDiffAt_mfderiv_uncurry_apply {ζ : X → TangentBundle IN N} {y w : X → W}
    {x₀ : X} (hΨ : ContMDiffAt (IN.prod 𝓘(ℝ, W)) I (m + 1) (uncurry Ψ) ((ζ x₀).proj, y x₀))
    (hζ : ContMDiffAt IX IN.tangent m ζ x₀) (hy : ContMDiffAt IX 𝓘(ℝ, W) m y x₀)
    (hw : ContMDiffAt IX 𝓘(ℝ, W) m w x₀) :
    ContMDiffAt IX I.tangent m (fun x ↦ (⟨Ψ (ζ x).proj (y x),
      mfderiv (IN.prod 𝓘(ℝ, W)) I (uncurry Ψ) ((ζ x).proj, y x) ((ζ x).snd, w x)⟩ :
        TangentBundle I M)) x₀ :=
  hΨ.mfderiv_apply_sectionAlong (b := fun x ↦ ((ζ x).proj, y x)) (s := fun x ↦ ((ζ x).snd, w x))
    ((contMDiff_equivTangentBundleProd_symm (I := IN) (M := N) (I' := 𝓘(ℝ, W))
      (M' := W)).contMDiffAt.comp x₀
        (hζ.prodMk (contMDiffAt_tangentBundle_mk_modelSpace hy hw))) le_rfl

/-- The fibre derivative of a family, applied to a fixed vector, is a regular field along it. -/
private theorem contMDiffAt_mfderiv_fibre_apply {ζ : X → TangentBundle IN N} {y : X → W}
    {x₀ : X} (hΨ : ContMDiffAt (IN.prod 𝓘(ℝ, W)) I (m + 1) (uncurry Ψ) ((ζ x₀).proj, y x₀))
    (hζ : ContMDiffAt IX IN.tangent m ζ x₀) (hy : ContMDiffAt IX 𝓘(ℝ, W) m y x₀) (v : W) :
    ContMDiffAt IX I.tangent m (fun x ↦
      (⟨Ψ (ζ x).proj (y x), mfderiv 𝓘(ℝ, W) I (Ψ (ζ x).proj) (y x) v⟩ : TangentBundle I M)) x₀ := by
  have hπ : ContMDiffAt IX IN m (fun x ↦ (ζ x).proj) x₀ := (contMDiffAt_totalSpace_iff.1 hζ).1
  -- On fixed vectors the fibre derivative is the differential of the family on `(0, v)`.
  refine (contMDiffAt_mfderiv_uncurry_apply (ζ := fun x ↦ ⟨(ζ x).proj, 0⟩) hΨ
    ((contMDiff_zeroSection ℝ (TangentSpace IN : N → Type _)).contMDiffAt.comp x₀ hπ) hy
    (contMDiffAt_const (c := v))).congr_of_eventuallyEq ?_
  filter_upwards [(hπ.prodMk hy).continuousAt.eventually
    (hΨ.eventually_mdifferentiableAt (by simp))] with x hx
  exact congrArg (TotalSpace.mk' E (Ψ (ζ x).proj (y x))) (hx.mfderiv_uncurry_apply_zero_mk v).symm

end Regularity

namespace SmoothTwoForm

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold IN 2 N]
  {σ : SmoothTwoForm I M} [FiniteDimensional ℝ W] {Ψ : N → W → M}
  {j : N → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
  {κ : ∀ p : N, M → TangentSpace IN p →L[ℝ] ℝ} {m : ℕ}

omit [FiniteDimensional ℝ E] in
/-- The Floer operator at `z` only depends on the germ of the map at `z`. -/
private theorem floerOperator_congr_of_eventuallyEq (σ : SmoothTwoForm I M)
    (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (Ks Kt : ℝ × ℝ → M → ℝ)
    {u u' : ℝ × ℝ → M} {z : ℝ × ℝ} (h : u =ᶠ[𝓝 z] u') :
    σ.floerOperator J Ks Kt u z = (σ.floerOperator J Ks Kt u' z : TangentSpace I (u z)) := by
  have hs : (fun s ↦ u (s, z.2)) =ᶠ[𝓝 z.1] fun s ↦ u' (s, z.2) :=
    (Continuous.prodMk_left z.2).continuousAt.eventually h
  have ht : (fun t ↦ u (z.1, t)) =ᶠ[𝓝 z.2] fun t ↦ u' (z.1, t) :=
    (Continuous.prodMk_right z.1).continuousAt.eventually h
  let F (x : M) (a b : TangentSpace I x) : TangentSpace I x :=
    a - σ.hamiltonianVectorField (Ks z) x + J z x (b - σ.hamiltonianVectorField (Kt z) x)
  -- With the velocities identified, only the base point `u z = u' z` remains.
  have key {x x' : M} (hx : x = x') (a b : E) : (F x a b : E) = F x' a b := by
    subst hx
    rfl
  rw [floerOperator_def, floerOperator_def]
  exact (congrArg₂ (F (u z)) hs.curveVelocity_eq ht.curveVelocity_eq).trans (key h.eq_of_nhds _ _)

variable (σ Ψ κ) in
/-- The difference between the derivative of the family `Ψ` in the direction `ζ` of the parameter
and the Hamiltonian vector field of the component `κ(ζ)`. -/
private def chartDefect (ζ : TangentBundle IN N) (y : W) : TangentSpace I (Ψ ζ.proj y) :=
  mfderiv IN I (fun p ↦ Ψ p y) ζ.proj ζ.snd -
    σ.hamiltonianVectorField (fun x ↦ κ ζ.proj x ζ.snd) (Ψ ζ.proj y)

omit [FiniteDimensional ℝ W] in
private theorem contMDiffAt_chartDefect (hσ : σ.IsNondegenerate) {q : TangentBundle IN N × W}
    (hΨ : ContMDiffAt (IN.prod 𝓘(ℝ, W)) I (m + 1) (uncurry Ψ) (q.1.proj, q.2))
    (hκ : ContMDiffAt (IN.tangent.prod I) 𝓘(ℝ) (m + 1)
      (fun p : TangentBundle IN N × M ↦ κ p.1.proj p.2 p.1.snd) (q.1, Ψ q.1.proj q.2)) :
    ContMDiffAt (IN.tangent.prod 𝓘(ℝ, W)) I.tangent m
      (fun p : TangentBundle IN N × W ↦
        (⟨Ψ p.1.proj p.2, chartDefect σ Ψ κ p.1 p.2⟩ : TangentBundle I M)) q := by
  have : IsManifold IN 1 N := .of_le (n := 2) one_le_two
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hπ : ContMDiffAt (IN.tangent.prod 𝓘(ℝ, W)) (IN.prod 𝓘(ℝ, W)) m
      (fun p : TangentBundle IN N × W ↦ (p.1.proj, p.2)) q :=
    ((contMDiffAt_proj (TangentSpace IN)).comp q contMDiffAt_fst).prodMk contMDiffAt_snd
  let K (ζ : TangentBundle IN N) (x : M) : ℝ := κ ζ.proj x ζ.snd
  have hK : ContMDiffAt (IN.tangent.prod I) 𝓘(ℝ) (m + 1) (uncurry K) (q.1, Ψ q.1.proj q.2) := hκ
  have hX := hσ.contMDiffAt_hamiltonianVectorField_uncurry (by simp) hK
  have hd : ContMDiffAt (IN.tangent.prod 𝓘(ℝ, W)) I.tangent m (fun p : TangentBundle IN N × W ↦
      (⟨Ψ p.1.proj p.2, mfderiv IN I (fun q ↦ Ψ q p.2) p.1.proj p.1.snd⟩ :
        TangentBundle I M)) q := by
    refine (contMDiffAt_mfderiv_uncurry_apply hΨ contMDiffAt_fst contMDiffAt_snd
      (contMDiffAt_const (c := (0 : W)))).congr_of_eventuallyEq ?_
    filter_upwards [hπ.continuousAt.eventually (hΨ.eventually_mdifferentiableAt (by simp))]
      with p hp
    exact congrArg (TotalSpace.mk' E (Ψ p.1.proj p.2))
      (hp.mfderiv_apply_inl_eq_of_eventuallyEq .rfl p.1.snd).symm
  exact hd.sub_sectionAlong
      (hX.comp q (contMDiffAt_fst.prodMk ((hΨ.of_le le_self_add).comp q hπ)))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [IsManifold IN 2 N] in
/-- The Floer operator of a chart pulled back from a family over a parameter manifold. -/
private theorem smul_inverse_floerOperator_eq
    {J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {Ks Kt : ℝ × ℝ → M → ℝ}
    {c : ℝ × ℝ → N} {z : ℝ × ℝ} {y : W} (r : ℝ) (hc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) IN c z)
    (hΨ : MDifferentiableAt IN I (fun p ↦ Ψ p y) (c z)) (hJ : J z = j (c z))
    (hKs : ∀ x, Ks z x = κ (c z) x (mfderiv 𝓘(ℝ, ℝ × ℝ) IN c z stdComplexLineReal))
    (hKt : ∀ x, Kt z x = κ (c z) x (mfderiv 𝓘(ℝ, ℝ × ℝ) IN c z stdComplexLineImag)) :
    r • (mfderiv 𝓘(ℝ, W) I (Ψ (c z)) y).inverse
        (σ.floerOperator J Ks Kt (fun w ↦ Ψ (c w) y) z) =
      (mfderiv 𝓘(ℝ, W) I (Ψ (c z)) y).inverse (chartDefect σ Ψ κ
          ⟨c z, r • mfderiv 𝓘(ℝ, ℝ × ℝ) IN c z stdComplexLineReal⟩ y) +
        (mfderiv 𝓘(ℝ, W) I (Ψ (c z)) y).inverse (j (c z) (Ψ (c z) y) (chartDefect σ Ψ κ
          ⟨c z, r • mfderiv 𝓘(ℝ, ℝ × ℝ) IN c z stdComplexLineImag⟩ y)) := by
  have hd := hΨ.hasMFDerivAt.comp z hc.hasMFDerivAt
  have key (v : ℝ × ℝ) (K : ℝ × ℝ → M → ℝ)
      (hK : ∀ x, K z x = κ (c z) x (mfderiv 𝓘(ℝ, ℝ × ℝ) IN c z v)) :
      chartDefect σ Ψ κ ⟨c z, r • mfderiv 𝓘(ℝ, ℝ × ℝ) IN c z v⟩ y =
        r • (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ Ψ (c w) y) z v -
          σ.hamiltonianVectorField (K z) (Ψ (c z) y)) := by
    have h1 : (fun x ↦ κ (c z) x (r • mfderiv 𝓘(ℝ, ℝ × ℝ) IN c z v)) = r • K z :=
      funext fun x ↦ by simp [hK]
    have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w ↦ Ψ (c w) y) z v =
        mfderiv IN I (fun p ↦ Ψ p y) (c z) (mfderiv 𝓘(ℝ, ℝ × ℝ) IN c z v) := congr($(hd.mfderiv) v)
    rw [chartDefect, h1, hamiltonianVectorField_const_smul, h2, smul_sub, map_smul]
  rw [key _ Ks hKs, key _ Kt hKt, σ.floerOperator_eq J Ks Kt (u := fun w ↦ Ψ (c w) y)
    hd.mdifferentiableAt, hJ,
    perturbedMFDeriv_apply_stdComplexLineReal, perturbedMFDeriv_apply_stdComplexLineImag]
  simp only [map_smul, map_add, smul_add]

/-- The structure `j` read in the charts `Ψ p`. -/
private def chartStructure (Ψ : N → W → M)
    (j : N → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (ζ : TangentBundle IN N)
    (y : W) : W →L[ℝ] W :=
  (mfderiv 𝓘(ℝ, W) I (Ψ ζ.proj) y).inverse ∘L
    j ζ.proj (Ψ ζ.proj y) ∘L mfderiv 𝓘(ℝ, W) I (Ψ ζ.proj) y

/-- The structure `j` in the charts `Ψ p`, the defect in the charts, and its image under `j` in the
charts, are regular in the tangent vector of the parameter manifold and the vector of `W`. -/
private theorem contMDiffAt_coefficients (hσ : σ.IsNondegenerate) {q : TangentBundle IN N × W}
    (hΨ : ContMDiffAt (IN.prod 𝓘(ℝ, W)) I (m + 1) (uncurry Ψ) (q.1.proj, q.2))
    (hi : (mfderiv 𝓘(ℝ, W) I (Ψ q.1.proj) q.2).IsInvertible)
    (hj : ContMDiffAt (IN.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) m
      (fun p : N × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2 (j p.1 p.2))
      (q.1.proj, Ψ q.1.proj q.2))
    (hκ : ContMDiffAt (IN.tangent.prod I) 𝓘(ℝ) (m + 1)
      (fun p : TangentBundle IN N × M ↦ κ p.1.proj p.2 p.1.snd) (q.1, Ψ q.1.proj q.2)) :
    ContMDiffAt (IN.tangent.prod 𝓘(ℝ, W)) 𝓘(ℝ, W →L[ℝ] W) m
        (uncurry (chartStructure (IN := IN) Ψ j)) q ∧
      ContMDiffAt (IN.tangent.prod 𝓘(ℝ, W)) 𝓘(ℝ, W) m
        (uncurry fun (ζ : TangentBundle IN N) y ↦ (mfderiv 𝓘(ℝ, W) I (Ψ ζ.proj) y).inverse
          (chartDefect σ Ψ κ ζ y)) q ∧
      ContMDiffAt (IN.tangent.prod 𝓘(ℝ, W)) 𝓘(ℝ, W) m
        (uncurry fun (ζ : TangentBundle IN N) y ↦ (mfderiv 𝓘(ℝ, W) I (Ψ ζ.proj) y).inverse
          (j ζ.proj (Ψ ζ.proj y) (chartDefect σ Ψ κ ζ y))) q := by
  have : IsManifold IN 1 N := .of_le (n := 2) one_le_two
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hπ : ContMDiffAt (IN.tangent.prod 𝓘(ℝ, W)) (IN.prod 𝓘(ℝ, W)) m
      (fun p : TangentBundle IN N × W ↦ (p.1.proj, p.2)) q :=
    ((contMDiffAt_proj (TangentSpace IN)).comp q contMDiffAt_fst).prodMk contMDiffAt_snd
  have hfib := contMDiffAt_mfderiv_fibre_apply hΨ contMDiffAt_fst contMDiffAt_snd
  have hinv {s : ∀ p : TangentBundle IN N × W, TangentSpace I (Ψ p.1.proj p.2)}
      (hs : ContMDiffAt (IN.tangent.prod 𝓘(ℝ, W)) I.tangent m
        (fun p ↦ (⟨Ψ p.1.proj p.2, s p⟩ : TangentBundle I M)) q) :
      ContMDiffAt (IN.tangent.prod 𝓘(ℝ, W)) 𝓘(ℝ, W) m
        (fun p ↦ (mfderiv 𝓘(ℝ, W) I (Ψ p.1.proj) p.2).inverse (s p)) q := by
    have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
    have h := ContMDiffAt.clm_bundle_inverse (E₁ := Trivial M W)
      (ϕ := fun p : TangentBundle IN N × W ↦ mfderiv 𝓘(ℝ, W) I (Ψ p.1.proj) p.2)
      (contMDiffAt_hom_trivial_of_forall_apply hfib) hi
    exact (Bundle.Trivial.contMDiffAt_mk_iff.1 (h.clm_bundle_apply hs)).2
  have hjs {s : ∀ p : TangentBundle IN N × W, TangentSpace I (Ψ p.1.proj p.2)}
      (hs : ContMDiffAt (IN.tangent.prod 𝓘(ℝ, W)) I.tangent m
        (fun p ↦ (⟨Ψ p.1.proj p.2, s p⟩ : TangentBundle I M)) q) :
      ContMDiffAt (IN.tangent.prod 𝓘(ℝ, W)) I.tangent m (fun p ↦
        (⟨Ψ p.1.proj p.2, j p.1.proj (Ψ p.1.proj p.2) (s p)⟩ : TangentBundle I M)) q :=
    (hj.comp q (((contMDiffAt_proj (TangentSpace IN)).comp q contMDiffAt_fst).prodMk
      ((hΨ.of_le le_self_add).comp q hπ))).clm_bundle_apply hs
  have hD := contMDiffAt_chartDefect hσ hΨ hκ
  exact ⟨contMDiffAt_clm_apply.2 fun v ↦ hinv (hjs (hfib v)), hinv hD, hinv (hjs hD)⟩

/-- **Uniform coefficients of the Floer equation in charts pulled back from a family.** Let
`Ψ p : W → M` be a family of maps over a manifold `N`, let `j p` be endomorphisms of `TM` and
`κ p x` linear forms on `T_p N`, for `x ∈ M`. Let `S` be a compact set of pairs `(ζ, y)` of a
tangent vector `ζ ∈ T_p N` and `y ∈ W` over which `Ψ` is of class `C^{m+1}` with invertible fibre
derivative, `j` is `C^m` and `κ` is `C^{m+1}`.

There is a constant `C` with the following property. Let `Φ z : W → M` be a family over the plane
with data `J`, `K_s`, `K_t`, and suppose that near `z` the family is `Ψ ∘ c` for a map `c` into `N`,
that `J z = j (c z)`, and that `K_s`, `K_t` at `z` are the values of `κ (c z)` on `∂_s c` and
`∂_t c`. If the vectors `r ∂_s c`, `r ∂_t c` with `y` lie in `S`, then the endomorphisms `J` and
the Floer operator multiplied by `r`, both read in the chart `Φ z`, have derivatives at `y` of
order at most `m` bounded by `C`. -/
theorem IsNondegenerate.exists_forall_norm_iteratedFDeriv_chart_le (hσ : σ.IsNondegenerate)
    {S : Set (TangentBundle IN N × W)} (hS : IsCompact S)
    (hΨ : ∀ q ∈ S, ContMDiffAt (IN.prod 𝓘(ℝ, W)) I (m + 1) (uncurry Ψ) (q.1.proj, q.2))
    (hi : ∀ q ∈ S, (mfderiv 𝓘(ℝ, W) I (Ψ q.1.proj) q.2).IsInvertible)
    (hj : ∀ q ∈ S, ContMDiffAt (IN.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) m
      (fun p : N × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2 (j p.1 p.2))
      (q.1.proj, Ψ q.1.proj q.2))
    (hκ : ∀ q ∈ S, ContMDiffAt (IN.tangent.prod I) 𝓘(ℝ) (m + 1)
      (fun p : TangentBundle IN N × M ↦ κ p.1.proj p.2 p.1.snd) (q.1, Ψ q.1.proj q.2)) :
    ∃ C, ∀ (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (Ks Kt : ℝ × ℝ → M → ℝ)
      (Φ : ℝ × ℝ → W → M) (z : ℝ × ℝ) (c : ℝ × ℝ → N) (r : ℝ) (y : W),
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) IN c z → (∀ᶠ w in 𝓝 z, Φ w = Ψ (c w)) → J z = j (c z) →
      (∀ x, Ks z x = κ (c z) x (mfderiv 𝓘(ℝ, ℝ × ℝ) IN c z stdComplexLineReal)) →
      (∀ x, Kt z x = κ (c z) x (mfderiv 𝓘(ℝ, ℝ × ℝ) IN c z stdComplexLineImag)) →
      (∀ v ∈ ({stdComplexLineReal, stdComplexLineImag} : Set (ℝ × ℝ)),
        ((⟨c z, r • mfderiv 𝓘(ℝ, ℝ × ℝ) IN c z v⟩ : TangentBundle IN N), y) ∈ S) →
      ∀ k : ℕ, k ≤ m →
        ‖iteratedFDeriv ℝ k (fun y ↦ (mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse ∘L
          J z (Φ z y) ∘L mfderiv 𝓘(ℝ, W) I (Φ z) y) y‖ ≤ C ∧
        ‖iteratedFDeriv ℝ k (fun y ↦ r • (mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse
          (σ.floerOperator J Ks Kt (fun w ↦ Φ w y) z)) y‖ ≤ C := by
  let g₁ (ζ : TangentBundle IN N) (y : W) : W := (mfderiv 𝓘(ℝ, W) I (Ψ ζ.proj) y).inverse
    (chartDefect σ Ψ κ ζ y)
  let g₂ (ζ : TangentBundle IN N) (y : W) : W := (mfderiv 𝓘(ℝ, W) I (Ψ ζ.proj) y).inverse
    (j ζ.proj (Ψ ζ.proj y) (chartDefect σ Ψ κ ζ y))
  have hreg (q) (hq : q ∈ S) := contMDiffAt_coefficients hσ (hΨ q hq) (hi q hq) (hj q hq) (hκ q hq)
  have hg₁ (q) (hq : q ∈ S) : ContMDiffAt (IN.tangent.prod 𝓘(ℝ, W)) 𝓘(ℝ, W) m (uncurry g₁) q :=
    (hreg q hq).2.1
  have hg₂ (q) (hq : q ∈ S) : ContMDiffAt (IN.tangent.prod 𝓘(ℝ, W)) 𝓘(ℝ, W) m (uncurry g₂) q :=
    (hreg q hq).2.2
  have : IsManifold IN 1 N := .of_le (n := 2) one_le_two
  obtain ⟨CA, hCA⟩ := hS.exists_forall_norm_iteratedFDeriv_right_le fun q hq ↦ (hreg q hq).1
  obtain ⟨C₁, hC₁⟩ := hS.exists_forall_norm_iteratedFDeriv_right_le hg₁
  obtain ⟨C₂, hC₂⟩ := hS.exists_forall_norm_iteratedFDeriv_right_le hg₂
  refine ⟨max CA (C₁ + C₂), fun J Ks Kt Φ z c r y hc hΦ hJ hKs hKt hv k hk ↦ ?_⟩
  have h₁ := hv _ (Or.inl rfl)
  have h₂ := hv _ (Or.inr rfl)
  have hz : Φ z = Ψ (c z) := hΦ.self_of_nhds
  constructor
  · rw [hz, hJ]
    exact (hCA _ h₁ k hk).trans (le_max_left _ _)
  · have hslice {g : TangentBundle IN N → W → W} {q : TangentBundle IN N × W}
        (hg : ContMDiffAt (IN.tangent.prod 𝓘(ℝ, W)) 𝓘(ℝ, W) m (uncurry g) q) :
        ContDiffAt ℝ k (g q.1) q.2 :=
      ((hg.comp q.2 (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt).of_le (mod_cast hk)
    have hev : (fun y ↦ r • (mfderiv 𝓘(ℝ, W) I (Φ z) y).inverse
        (σ.floerOperator J Ks Kt (fun w ↦ Φ w y) z)) =ᶠ[𝓝 y]
        g₁ ⟨c z, r • mfderiv 𝓘(ℝ, ℝ × ℝ) IN c z stdComplexLineReal⟩ +
          g₂ ⟨c z, r • mfderiv 𝓘(ℝ, ℝ × ℝ) IN c z stdComplexLineImag⟩ := by
      have hcy : ∀ᶠ y' in 𝓝 y, MDifferentiableAt IN I (fun p ↦ Ψ p y') (c z) := by
        filter_upwards [(Continuous.prodMk_right (c z)).continuousAt.eventually
          ((hΨ _ h₁).eventually_mdifferentiableAt (by simp))] with y' hy'
        exact hy'.comp (c z) (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
      filter_upwards [hcy] with y' hy'
      rw [hz]
      exact (congrArg (fun v : E ↦ r • (mfderiv 𝓘(ℝ, W) I (Ψ (c z)) y').inverse v)
        (σ.floerOperator_congr_of_eventuallyEq J Ks Kt (hΦ.mono fun w hw ↦ congrFun hw y'))).trans
        (smul_inverse_floerOperator_eq r hc hy' hJ hKs hKt)
    have hd₂ := hslice (hg₂ _ h₂)
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_add_apply (hslice (hg₁ _ h₁)) hd₂]
    exact ((norm_add_le _ _).trans (add_le_add (hC₁ _ h₁ k hk) (hC₂ _ h₂ k hk))).trans
      (le_max_right _ _)

end SmoothTwoForm

end TauCeti
