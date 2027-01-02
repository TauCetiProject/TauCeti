/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.CompactFamily
import TauCeti.Analysis.Calculus.ContDiff.Prod

/-!
# Truncating Floer data on a domain with ends

Let `U ⊆ ℝ × ℝ` be open, with a conformal weight `ρ`. The conformal Floer section over `U` is
`C^(n+1)` if the almost complex structures `J(z, y)` and the zeroth-order term of the Floer operator
are uniformly `C^(n+1)` in the target point `y` over `U`
(`TauCeti.SymplecticForm.contDiff_floerConformalSection_of_isUniformlyContDiffOn`). Smooth data on a
symplectic vector space `V` need not satisfy such bounds, since `V` is not compact. For the study of
solutions with values in a compact set `B` the data may be changed away from `B`.

Suppose that off a compact set `Z ⊆ U` the data belong to finitely many compact families, as on a
surface with cylindrical ends: at `z ∈ U ∖ Z` the Hamiltonians are `K_s(z) = a H_i(τ)` and
`K_t(z) = b H_i(τ)` and the structure is `J(z) = J_i(t)`, for one of finitely many ends `i`, for
`τ, t ∈ [0, 1]`, and for numbers `a`, `b` with `|ρ(z)^(-1/2) a| ≤ 1` and `|ρ(z)^(-1/2) b| ≤ 1`.
On an end where the perturbation is `H_i(t) dt`, the numbers `a` and `b` are the components of the
form `dt`, and the bounds say that `dt` has norm at most one in the metric `ρ (ds² + dt²)`.

With a smooth compactly supported function `χ` equal to `1` near `B`, replace the Hamiltonians by
their products with `χ(y)`, and `J(z, y)` by `J(z, χ(y) y)`. Then all derivatives in `y` of the new
structures and of the new zeroth-order term, in the orthonormal frame of `ρ`, are bounded uniformly
over `U`: over `Z` because these maps are constant in `y` off a compact set, and off `Z` because
they belong there to a compact family of such maps.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `contDiffOn_and_exists_forall_norm_iteratedFDeriv_cutoff_le`: the truncated data of a single datum
  are smooth, with uniformly bounded derivatives of every order in the target point.
* `exists_floerFamily_eventually_nhdsSet_eq_and_isUniformlyContDiffOn`: for a smooth family of data,
  a smooth family equal to it near `B`, for which the structures and the zeroth-order term are
  uniformly `C^n` in the target point for every `n` and every parameter.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.1 and Appendix B.
-/

public section

open Filter Function Set Topology
open scoped NNReal

namespace TauCeti.SymplecticForm

/-- **Uniform bounds from a compact set and finitely many compact families.** Let `F(z, y)` be
smooth on `U × V` and constant in `y` off a compact set `D`, for every `z ∈ U`. Suppose that off a
compact set `Z ⊆ U` the map `F(z, ·)` is one of the maps `Φ_i(p, ·)` of finitely many smooth
families, for a parameter `p` in a compact set `Q`. Then the derivatives in `y` of any order of `F`
are bounded uniformly in `z ∈ U`. -/
private theorem exists_forall_norm_iteratedFDeriv_le {X V Y P ι : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup P] [NormedSpace ℝ P] [Finite ι] {U Z : Set X}
    {F : X → V → Y} {D : Set V} {Φ : ι → P → V → Y} {Q : Set P} (hU : IsOpen U) (hZ : IsCompact Z)
    (hZU : Z ⊆ U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry F) (U ×ˢ univ)) (hD : IsCompact D)
    (hFD : ∀ z ∈ U, ∃ c, ∀ y ∉ D, F z y = c)
    (hΦ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (uncurry (Φ i))) (hQ : IsCompact Q)
    (hΦD : ∀ i, ∀ p ∈ Q, ∃ c, ∀ y ∉ D, Φ i p y = c)
    (hend : ∀ z ∈ U, z ∉ Z → ∃ i, ∃ p ∈ Q, F z = Φ i p) (k : ℕ) :
    ∃ C : ℝ≥0, ∀ z ∈ U, ∀ y, ‖iteratedFDeriv ℝ k (F z) y‖ ≤ C := by
  have := Fintype.ofFinite ι
  have hk : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  obtain ⟨C, hC⟩ := (hF.of_le hk).exists_forall_norm_iteratedFDeriv_le_of_isCompact hU hZ hZU hD
    fun z hz ↦ hFD z (hZU hz)
  choose C' hC' using fun i ↦ ((hΦ i).of_le hk).contDiffOn
    |>.exists_forall_norm_iteratedFDeriv_le_of_isCompact isOpen_univ hQ (subset_univ Q) hD (hΦD i)
  refine ⟨C ⊔ Finset.univ.sup C', fun z hz y ↦ ?_⟩
  by_cases hzZ : z ∈ Z
  · exact (hC z hzZ y).trans (mod_cast le_sup_left)
  · obtain ⟨i, p, hp, hFp⟩ := hend z hz hzZ
    rw [hFp]
    exact (hC' i p hp y).trans (mod_cast (Finset.le_sup (Finset.mem_univ i)).trans le_sup_right)

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : ι → ℝ → V → ℝ} {Je : ι → ℝ → V → V →L[ℝ] V} {χ : V → ℝ}

/-- The model on an end `i` of the zeroth-order term of the truncated data: for `p = ((a, b), τ, t)`
it is `-a X_{χ H_i(τ)}(y) - J_i(t, χ(y) y) (b X_{χ H_i(τ)}(y))`. -/
private noncomputable def endModel (ω : SymplecticForm V) (H : ι → ℝ → V → ℝ)
    (Je : ι → ℝ → V → V →L[ℝ] V) (χ : V → ℝ) (i : ι) (p : (ℝ × ℝ) × ℝ × ℝ) (y : V) : V :=
  -(p.1.1 • ω.hamiltonianVectorField (fun y ↦ χ y * H i p.2.1 y) y) -
    Je i p.2.2 (χ y • y) (p.1.2 • ω.hamiltonianVectorField (fun y ↦ χ y * H i p.2.1 y) y)

private theorem contDiff_endModel (ω : SymplecticForm V) {i : ι}
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry (H i))) (hJe : ContDiff ℝ (⊤ : ℕ∞) (uncurry (Je i)))
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) : ContDiff ℝ (⊤ : ℕ∞) (uncurry (endModel ω H Je χ i)) := by
  have hHχ : ContDiff ℝ ((⊤ : ℕ∞) + 1) (uncurry fun t y ↦ χ y * H i t y) :=
    (hχ.comp contDiff_snd).mul hH
  have hX : ContDiff ℝ (⊤ : ℕ∞) fun q : ((ℝ × ℝ) × ℝ × ℝ) × V ↦
      ω.hamiltonianVectorField (fun y ↦ χ y * H i q.1.2.1 y) q.2 :=
    (ω.contDiff_hamiltonianVectorField_uncurry hHχ).comp (contDiff_fst.snd.fst.prodMk contDiff_snd)
  have hJq : ContDiff ℝ (⊤ : ℕ∞) fun q : ((ℝ × ℝ) × ℝ × ℝ) × V ↦ Je i q.1.2.2 (χ q.2 • q.2) :=
    hJe.comp (contDiff_fst.snd.snd.prodMk ((hχ.comp contDiff_snd).smul contDiff_snd))
  exact (contDiff_fst.fst.fst.smul hX).neg.sub (hJq.clm_apply (contDiff_fst.fst.snd.smul hX))

variable [Finite ι] {U Z : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}

/-- **Truncated data have bounded derivatives in the target.** Let `J(z, y)`, `K_s` and `K_t` be
smooth on `U × V`, for an open set `U` with a positive smooth weight `ρ`. Suppose that at the points
`z` of `U` off a compact set `Z ⊆ U` they are `J_i(t, y)`, `a H_i(τ, y)` and `b H_i(τ, y)`, for one
of finitely many indices `i`, for `τ, t ∈ [0, 1]`, and for numbers `a`, `b` with
`|ρ(z)^(-1/2) a| ≤ 1` and `|ρ(z)^(-1/2) b| ≤ 1`, where `H_i` and `J_i` are smooth.

Then for a smooth compactly supported function `χ` on `V`, the structures `J(z, χ(y) y)`, the
Hamiltonians `χ K_s` and `χ K_t`, and their zeroth-order term in the orthonormal frame of `ρ`, are
smooth on `U × V`, and for every `k` the derivatives in `y` of order `k` of the structures and of
the zeroth-order term are bounded uniformly over `U`. -/
theorem contDiffOn_and_exists_forall_norm_iteratedFDeriv_cutoff_le (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    (hU : IsOpen U) (hρs : ContDiffOn ℝ (⊤ : ℕ∞) ρ U) (hρ : ∀ z ∈ U, 0 < ρ z)
    (hZ : IsCompact Z) (hZU : Z ⊆ U) (hH : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (uncurry (H i)))
    (hJe : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (uncurry (Je i)))
    (hend : ∀ z ∈ U, z ∉ Z → ∃ i, ∃ τ ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, ∃ a b : ℝ,
      |(√(ρ z))⁻¹ * a| ≤ 1 ∧ |(√(ρ z))⁻¹ * b| ≤ 1 ∧
        J z = Je i t ∧ (∀ y, Ks z y = a * H i τ y) ∧ ∀ y, Kt z y = b * H i τ y)
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry J) (U ×ˢ univ))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry Ks) (U ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry Kt) (U ×ˢ univ))
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) :
    let J₁ : ℝ × ℝ → V → V →L[ℝ] V := fun z y ↦ J z (χ y • y)
    let Ks₁ : ℝ × ℝ → V → ℝ := fun z y ↦ χ y * Ks z y
    let Kt₁ : ℝ × ℝ → V → ℝ := fun z y ↦ χ y * Kt z y
    let G₁ := ω.floerConformalZerothOrder ρ J₁ Ks₁ Kt₁
    ContDiffOn ℝ (⊤ : ℕ∞) (uncurry J₁) (U ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry Ks₁) (U ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry Kt₁) (U ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry G₁) (U ×ˢ univ) ∧
      ∀ k, ∃ C : ℝ≥0, ∀ z ∈ U, ∀ y,
        ‖iteratedFDeriv ℝ k (J₁ z) y‖ ≤ C ∧ ‖iteratedFDeriv ℝ k (G₁ z) y‖ ≤ C := by
  intro J₁ Ks₁ Kt₁ G₁
  have hJ₁ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry J₁) (U ×ˢ univ) :=
    hJ.comp (contDiff_fst.prodMk ((hχ.comp contDiff_snd).smul contDiff_snd)).contDiffOn
      fun q hq ↦ ⟨hq.1, mem_univ _⟩
  have hKs₁ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry Ks₁) (U ×ˢ univ) :=
    (hχ.comp contDiff_snd).contDiffOn.mul hKs
  have hKt₁ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry Kt₁) (U ×ˢ univ) :=
    (hχ.comp contDiff_snd).contDiffOn.mul hKt
  have hG₁ := ω.contDiffOn_uncurry_floerConformalZerothOrder (n := (⊤ : ℕ∞)) hU hρs hρ hJ₁
    (by simpa using hKs₁) (by simpa using hKt₁)
  have hχ0 {y : V} (hy : y ∉ tsupport χ) : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
  have hX (k : V → ℝ) {y : V} (hy : y ∉ tsupport χ) :
      ω.hamiltonianVectorField (fun y ↦ χ y * k y) y = 0 :=
    ω.hamiltonianVectorField_eq_zero_of_notMem_tsupport fun h ↦ hy (tsupport_mul_subset_left h)
  refine ⟨hJ₁, hKs₁, hKt₁, hG₁, fun k ↦ ?_⟩
  -- The truncated structures are constant off the support of `χ`.
  obtain ⟨C, hC⟩ := exists_forall_norm_iteratedFDeriv_le
    (Φ := fun i (t : ℝ) y ↦ Je i t (χ y • y)) (Q := Icc 0 1) hU hZ hZU hJ₁ hχc.isCompact
    (fun z _ ↦ ⟨J z 0, fun y hy ↦ by simp only [J₁, hχ0 hy, zero_smul]⟩)
    (fun i ↦ (hJe i).comp (contDiff_fst.prodMk ((hχ.comp contDiff_snd).smul contDiff_snd)))
    isCompact_Icc (fun i t _ ↦ ⟨Je i t 0, fun y hy ↦ by simp only [hχ0 hy, zero_smul]⟩)
    (fun z hz hzZ ↦ by
      obtain ⟨i, -, -, t, ht, -, -, -, -, h, -⟩ := hend z hz hzZ
      exact ⟨i, t, ht, by simp only [J₁, h]⟩) k
  -- The zeroth-order term vanishes there, and off `Z` it is one of the models `endModel`.
  obtain ⟨C', hC'⟩ := exists_forall_norm_iteratedFDeriv_le (Φ := endModel ω H Je χ)
    (Q := (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    hU hZ hZU hG₁ hχc.isCompact
    (fun z _ ↦ ⟨0, fun _ hy ↦ ω.floerConformalZerothOrder_mul_eq_zero _ _ _ _ z hy⟩)
    (fun i ↦ contDiff_endModel ω (hH i) (hJe i) hχ)
    ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
    (fun i p _ ↦ ⟨0, fun y hy ↦ by
      simp only [endModel, hX _ hy, smul_zero, map_zero, neg_zero, sub_zero]⟩)
    (fun z hz hzZ ↦ by
      obtain ⟨i, τ, hτ, t, ht, a, b, ha, hb, hJz, hs, ht'⟩ := hend z hz hzZ
      refine ⟨i, (((√(ρ z))⁻¹ * a, (√(ρ z))⁻¹ * b), τ, t),
        ⟨⟨abs_le.1 ha, abs_le.1 hb⟩, hτ, ht⟩, funext fun y ↦ ?_⟩
      rw [ω.floerConformalZerothOrder_eq_of_eq_const_mul ρ J₁ (k := fun y ↦ χ y * H i τ y)
        (a := a) (b := b) (funext fun y ↦ by simp only [Ks₁, hs]; ring)
        (funext fun y ↦ by simp only [Kt₁, ht']; ring)]
      simp only [endModel, J₁, hJz]) k
  exact ⟨C ⊔ C', fun z hz y ↦ ⟨(hC z hz y).trans (mod_cast le_sup_left),
    (hC' z hz y).trans (mod_cast le_sup_right)⟩⟩

/-- **Truncated families of Floer data.** For parameters `p` in a set `O` let `J_p(z, y)`, `K_{s,p}`
and `K_{t,p}` be smooth on `O × U × V`, for an open set `U` with a positive smooth weight `ρ`.
Suppose that for every `p ∈ O`, at the points `z` of `U` off a compact set `Z ⊆ U`, the data are
`J_i(t, y)`, `a H_i(τ, y)` and `b H_i(τ, y)`, for one of finitely many indices `i`, for
`τ, t ∈ [0, 1]`, and for numbers `a`, `b` with `|ρ(z)^(-1/2) a| ≤ 1` and `|ρ(z)^(-1/2) b| ≤ 1`,
where `H_i` and `J_i` are smooth.

For a compact set `B` there are data `J'_p`, `K'_{s,p}`, `K'_{t,p}`, smooth on `O × U × V` and zero
for `z ∉ U`, that agree with the given ones for `y` near `B` and `z ∈ U`, with a neighbourhood of
`B` that does not depend on `p`. For every `p ∈ O` the structure `J'_p` is bounded and, for every
`n`, both `J'_p` and the zeroth-order term of the Floer operator, in the orthonormal frame of `ρ`,
are uniformly `C^n` in `y` over `U`. The values of `J'_p` over `U` are values of `J_p`, so `J'_p` is
almost complex if `J_p` is, and over the points where the data at two parameters agree, the new data
at these parameters agree. -/
theorem exists_floerFamily_eventually_nhdsSet_eq_and_isUniformlyContDiffOn {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {O : Set P} {B : Set V}
    {J : P → ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : P → ℝ × ℝ → V → ℝ} (ω : SymplecticForm V)
    (hU : IsOpen U) (hρs : ContDiffOn ℝ (⊤ : ℕ∞) ρ U) (hρ : ∀ z ∈ U, 0 < ρ z)
    (hZ : IsCompact Z) (hZU : Z ⊆ U) (hH : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (uncurry (H i)))
    (hJe : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (uncurry (Je i)))
    (hend : ∀ p ∈ O, ∀ z ∈ U, z ∉ Z → ∃ i, ∃ τ ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, ∃ a b : ℝ,
      |(√(ρ z))⁻¹ * a| ≤ 1 ∧ |(√(ρ z))⁻¹ * b| ≤ 1 ∧
        J p z = Je i t ∧ (∀ y, Ks p z y = a * H i τ y) ∧ ∀ y, Kt p z y = b * H i τ y)
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry J)) ((O ×ˢ U) ×ˢ univ))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Ks)) ((O ×ˢ U) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Kt)) ((O ×ˢ U) ×ˢ univ))
    (hB : IsCompact B) :
    ∃ (J' : P → ℝ × ℝ → V → V →L[ℝ] V) (Ks' Kt' : P → ℝ × ℝ → V → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry J')) ((O ×ˢ U) ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Ks')) ((O ×ˢ U) ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Kt')) ((O ×ˢ U) ×ˢ univ) ∧
      (∀ p, ∀ z ∉ U, J' p z = 0 ∧ Ks' p z = 0 ∧ Kt' p z = 0) ∧
      (∀ᶠ y in 𝓝ˢ B, ∀ p, ∀ z ∈ U,
        J' p z y = J p z y ∧ Ks' p z y = Ks p z y ∧ Kt' p z y = Kt p z y) ∧
      (∀ p, ∀ z ∈ U, range (J' p z) ⊆ range (J p z)) ∧
      (∀ p q z, J p z = J q z → Ks p z = Ks q z → Kt p z = Kt q z →
        J' p z = J' q z ∧ Ks' p z = Ks' q z ∧ Kt' p z = Kt' q z) ∧
      ∀ p ∈ O, (∃ C, ∀ z y, ‖J' p z y‖ ≤ C) ∧
        ∀ n, IsUniformlyContDiffOn n U univ (J' p) ∧
          IsUniformlyContDiffOn n U univ
            (ω.floerConformalZerothOrder ρ (J' p) (Ks' p) (Kt' p)) := by
  obtain ⟨χ, hχ, -, hχ1, hχc, -⟩ := hB.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ
    (subset_univ B)
  -- Truncate the data at every parameter, and extend them by zero off `U`.
  let J₁ : P → ℝ × ℝ → V → V →L[ℝ] V := fun p z y ↦ J p z (χ y • y)
  let T (K : P → ℝ × ℝ → V → ℝ) : P → ℝ × ℝ → V → ℝ := fun p z y ↦ χ y * K p z y
  have hJ₁ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry J₁)) ((O ×ˢ U) ×ˢ univ) :=
    hJ.comp (contDiff_fst.prodMk ((hχ.comp contDiff_snd).smul contDiff_snd)).contDiffOn
      fun q hq ↦ ⟨hq.1, mem_univ _⟩
  have hχ' : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × V ↦ χ q.2) ((O ×ˢ U) ×ˢ univ) :=
    (hχ.comp contDiff_snd).contDiffOn
  refine ⟨fun p ↦ U.indicator (J₁ p), fun p ↦ U.indicator (T Ks p), fun p ↦ U.indicator (T Kt p),
    hJ₁.congr fun q hq ↦ congrFun (indicator_of_mem hq.1.2 _) _,
    (hχ'.mul hKs).congr fun q hq ↦ congrFun (indicator_of_mem hq.1.2 _) _,
    (hχ'.mul hKt).congr fun q hq ↦ congrFun (indicator_of_mem hq.1.2 _) _,
    fun p z hz ↦ ⟨indicator_of_notMem hz _, indicator_of_notMem hz _, indicator_of_notMem hz _⟩,
    (eventually_nhdsSet_iff_forall.2 hχ1).mono fun y hy p z hz ↦ by simp [hz, J₁, T, hy],
    fun p z hz ↦ ?_, fun p q z h₁ h₂ h₃ ↦ ?_, fun p hp ↦ ?_⟩
  · simp only [indicator_of_mem hz]
    exact range_subset_iff.2 fun y ↦ mem_range_self _
  · by_cases hz : z ∈ U <;> simp [hz, J₁, T, h₁, h₂, h₃]
  have hs : MapsTo (Prod.mk p) U (O ×ˢ U) := fun _ ↦ mk_mem_prod hp
  obtain ⟨hJp, -, -, hGp, hb⟩ :=
    ω.contDiffOn_and_exists_forall_norm_iteratedFDeriv_cutoff_le hU hρs hρ hZ hZU hH hJe
      (hend p hp) (hJ.comp_prodMap_prodMk_right hs) (hKs.comp_prodMap_prodMk_right hs)
      (hKt.comp_prodMap_prodMk_right hs) hχ hχc
  refine ⟨?_, fun n ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨C, hC⟩ := hb 0
    refine ⟨C, fun z y ↦ ?_⟩
    by_cases hz : z ∈ U
    · simpa [hz] using (hC z hz y).1
    · simp [hz]
  · exact (IsUniformlyContDiffOn.of_norm_iteratedFDeriv_le hU isOpen_univ convex_univ
      (hJp.of_le (mod_cast le_top)) fun k _ _ ↦ (hb k).elim fun C h ↦
        ⟨C, fun z hz y _ ↦ (h z hz y).1⟩).congr isOpen_univ fun z hz y _ ↦
          congrFun (indicator_of_mem hz _) y
  · refine (IsUniformlyContDiffOn.of_norm_iteratedFDeriv_le hU isOpen_univ convex_univ
      (hGp.of_le (mod_cast le_top)) fun k _ _ ↦ (hb k).elim fun C h ↦
        ⟨C, fun z hz y _ ↦ (h z hz y).2⟩).congr isOpen_univ fun z hz y _ ↦ ?_
    simp only [floerConformalZerothOrder_def, floerZerothOrder_def, indicator_of_mem hz, J₁, T]

end TauCeti.SymplecticForm
