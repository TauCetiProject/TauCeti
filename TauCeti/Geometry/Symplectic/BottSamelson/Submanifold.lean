/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Constructions
public import TauCeti.Geometry.Manifold.AnalyticSubmanifold.DefiningEquations
public import TauCeti.Geometry.Manifold.Instances.Projectivization
import TauCeti.Geometry.Manifold.Complex.Immersion
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic

/-!
# The word `121` Bott–Samelson variety is a compact complex threefold

The Bott–Samelson variety of the word `121` is

`X = {(L₁, P, L) | L₁ ⊆ P₀, L₁ ⊆ P, L ⊆ P}`,

with `L₁, L` lines and `P` a plane in `ℂ³`, and `P₀ = span(e₀, e₁)`. Writing each line as a point
of `ℂP² = ℙ ℂ (Fin 3 → ℂ)` and each plane `P` as the kernel of a nonzero linear form `m`, that is as
the point `[m]` of the dual projective plane, `X` is the subset
(`TauCeti.BottSamelson.variety`)

`{([v₁], [m], [v]) | v₁ 2 = 0, m ⬝ v₁ = 0, m ⬝ v = 0} ⊆ ℂP² × ℂP² × ℂP²`

(`TauCeti.BottSamelson.mk_mem_variety_iff`), cut out by three bihomogeneous equations which are
linear in each factor. With this description of the planes the incidence conditions are
holomorphic; describing `P` instead by its orthogonal line `P^⊥ = [conj m]` would make the
condition `L ⊆ P` antiholomorphic in the plane coordinate.

This file shows that `X` is a compact complex analytic submanifold of `ℂP² × ℂP² × ℂP²` of complex
dimension three (`TauCeti.BottSamelson.isMAnalyticSubmanifold_variety`,
`TauCeti.BottSamelson.isCompact_variety`), so that it carries a complex manifold structure for which
its inclusion is a holomorphic embedding
(`TauCeti.IsMAnalyticSubmanifold.exists_isSmoothEmbedding`). This file fixes such a structure
(`TauCeti.BottSamelson.varietyChartedSpace`), making `X` a complex analytic threefold and a real
manifold modelled on `ℂ³` whose inclusion is an analytic embedding
(`TauCeti.BottSamelson.isSmoothEmbedding_subtypeVal_variety`). This is the manifold on which forms
and moment maps of the ambient product restrict to `X`, in
`TauCeti.Geometry.Symplectic.BottSamelson.Restriction`.

**Local equations.** On the product `U_i × U_j × U_k` of standard affine opens, where the `i`-th,
`j`-th and `k`-th homogeneous coordinates of the three points are nonzero, normalize these
coordinates to `1`. With normalized coordinates `a`, `b`, `c`, the variety is cut out by the
three equations `a 2 = 0`, `b ⬝ a = 0`, `b ⬝ c = 0`
(`TauCeti.BottSamelson.mem_variety_iff_of_mem_affineOpen`), analytic functions of the affine
coordinates. Their differential is surjective along `X`: at a point of `X`, the three equations
can be prescribed arbitrarily along an affine family of normalized coordinates through the point,
moving `a` in the direction `e₂` and in the direction of its other coordinate in `{0, 1}`, or moving
`b` instead when `b` is a multiple of `e₂`, and moving `c` in a direction `e_r` with `b r ≠ 0`. A
map admitting such a right inverse is regular at the point
(`TauCeti.isRegularPoint_of_comp_eventuallyEq_id`), so `X` is a regular zero set in every such
chart (`TauCeti.isMAnalyticSubmanifold_iff_locally_eq_zero`).

## Main definitions

* `TauCeti.BottSamelson.variety`: the word `121` Bott–Samelson variety in `ℂP² × ℂP² × ℂP²`.
* `TauCeti.BottSamelson.varietyChartedSpace` (the instance
  `TauCeti.BottSamelson.instChartedSpaceVariety`) and `TauCeti.BottSamelson.instIsManifoldVariety`:
  its complex analytic structure, with underlying real manifold
  `TauCeti.BottSamelson.instIsManifoldRealVariety`.

## Main results

* `TauCeti.BottSamelson.mk_mem_variety_iff`: membership in homogeneous coordinates, and
  `TauCeti.BottSamelson.variety.ind`: induction on the points of the variety in these coordinates.
* `TauCeti.BottSamelson.mem_variety_iff_of_mem_affineOpen`: the equations of the variety in the
  products of standard affine charts.
* `TauCeti.BottSamelson.isMAnalyticSubmanifold_variety`: it is a three-dimensional complex
  analytic submanifold.
* `TauCeti.BottSamelson.isClosed_variety`, `TauCeti.BottSamelson.isCompact_variety`: it is closed,
  hence compact.
* `TauCeti.BottSamelson.isSmoothEmbedding_subtypeVal_variety`,
  `TauCeti.BottSamelson.isSmoothEmbedding_subtypeVal_variety_real`: its inclusion is an analytic
  embedding, and a smooth embedding of the underlying real manifolds.

## References

* M. Demazure, *Désingularisation des variétés de Schubert généralisées*, Annales scientifiques de
  l'École Normale Supérieure 7 (1974), 53–88 (Bott–Samelson varieties as iterated incidence
  varieties).
* L. Escobar, *Brick manifolds and toric varieties of brick polytopes*, Electron. J. Combin. 23
  (2016), §3.2 (Bott–Samelson varieties inside products of Grassmannians).
-/

public section

open Set Function Projectivization
open scoped ContDiff Manifold LinearAlgebra.Projectivization Topology

namespace TauCeti.BottSamelson

/-- The **Bott–Samelson variety of the word `121`**, as the set of triples `([v₁], [m], [v])` of
points of `ℂP²` with `v₁ 2 = 0`, `m ⬝ v₁ = 0` and `m ⬝ v = 0`. Read `[v₁]` and `[v]` as the lines
`L₁` and `L` of `ℂ³`, and `[m]` as the plane `P = ker m`: the conditions say `L₁ ⊆ P₀`, `L₁ ⊆ P`
and `L ⊆ P`, for `P₀ = span(e₀, e₁) = ker e₂`. -/
def variety : Set (ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)) :=
  {p | p.1.orthogonal (mk ℂ (Pi.single 2 1) (by simp)) ∧ p.2.1.orthogonal p.1 ∧
    p.2.1.orthogonal p.2.2}

/-- Membership in the word `121` Bott–Samelson variety: the three orthogonality conditions. -/
theorem mem_variety_iff (p : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)) :
    p ∈ variety ↔ p.1.orthogonal (mk ℂ (Pi.single 2 1) (by simp)) ∧ p.2.1.orthogonal p.1 ∧
      p.2.1.orthogonal p.2.2 :=
  Iff.rfl

/-- **The word `121` Bott–Samelson variety in homogeneous coordinates.** The triple of the lines
spanned by `v₁`, `m` and `v` lies in the variety exactly when `v₁ 2 = 0`, `m ⬝ v₁ = 0` and
`m ⬝ v = 0`. -/
@[simp]
theorem mk_mem_variety_iff {v₁ m v : Fin 3 → ℂ} (hv₁ : v₁ ≠ 0) (hm : m ≠ 0) (hv : v ≠ 0) :
    (mk ℂ v₁ hv₁, mk ℂ m hm, mk ℂ v hv) ∈ variety ↔ v₁ 2 = 0 ∧ m ⬝ᵥ v₁ = 0 ∧ m ⬝ᵥ v = 0 := by
  simp [mem_variety_iff, orthogonal_mk, dotProduct_single]

/-- **Induction on the points of the variety in homogeneous coordinates**: a property of the points
of `X` holds once it holds at every point `([v₁], [m], [v])` of `X`. -/
@[elab_as_elim]
theorem variety.ind {motive : variety → Prop}
    (h : ∀ (v₁ m v : Fin 3 → ℂ) (hv₁ : v₁ ≠ 0) (hm : m ≠ 0) (hv : v ≠ 0)
      (hx : (mk ℂ v₁ hv₁, mk ℂ m hm, mk ℂ v hv) ∈ variety), motive ⟨_, hx⟩)
    (x : variety) : motive x := by
  obtain ⟨⟨x₁, x₂, x₃⟩, hx⟩ := x
  induction x₁ with | h v₁ hv₁ => ?_
  induction x₂ with | h m hm => ?_
  induction x₃ with | h v hv => ?_
  exact h v₁ m v hv₁ hm hv hx

/-- The variety contains the torus-fixed triple `([e₀], [e₂], [e₀])`, the flag `(L₁, P, L)` with
`L₁ = L = span(e₀)` and `P = ker e₂ = P₀`. -/
theorem mk_single_mem_variety :
    (mk ℂ (Pi.single 0 1 : Fin 3 → ℂ) (by simp), mk ℂ (Pi.single 2 1 : Fin 3 → ℂ) (by simp),
      mk ℂ (Pi.single 0 1 : Fin 3 → ℂ) (by simp)) ∈ variety := by
  simp [dotProduct_single]

theorem variety_nonempty : variety.Nonempty :=
  ⟨_, mk_single_mem_variety⟩

/-! ### Local equations -/

/-- The three incidence equations `a 2`, `b ⬝ a`, `b ⬝ c` of the variety in homogeneous
coordinates `(a, b, c)`. -/
private def incidenceMap (q : (Fin 3 → ℂ) × (Fin 3 → ℂ) × (Fin 3 → ℂ)) : Fin 3 → ℂ :=
  ![q.1 2, q.2.1 ⬝ᵥ q.1, q.2.1 ⬝ᵥ q.2.2]

private theorem contDiff_incidenceMap : ContDiff ℂ ω incidenceMap := by
  have hdot : ContDiff ℂ ω fun q : (Fin 3 → ℂ) × (Fin 3 → ℂ) ↦ q.1 ⬝ᵥ q.2 := by
    simp only [dotProduct]
    fun_prop
  refine contDiff_pi.2 fun r ↦ ?_
  fin_cases r
  · exact contDiff_apply ℂ (fun _ ↦ ℂ) 2 |>.comp contDiff_fst
  · exact hdot.comp ((contDiff_fst.comp contDiff_snd).prodMk contDiff_fst)
  · exact hdot.comp ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_snd))

private theorem incidenceMap_eq_zero_iff (q : (Fin 3 → ℂ) × (Fin 3 → ℂ) × (Fin 3 → ℂ)) :
    incidenceMap q = 0 ↔ q.1 2 = 0 ∧ q.2.1 ⬝ᵥ q.1 = 0 ∧ q.2.1 ⬝ᵥ q.2.2 = 0 := by
  simp [incidenceMap]

/-- The homogeneous coordinates of a point of `ℂP²` normalized to have `i`-th entry `1`; they
represent the point on the standard affine open of `i`. -/
private noncomputable def normalizedRep (i : Fin 3) (x : ℙ ℂ (Fin 3 → ℂ)) : Fin 3 → ℂ :=
  Fin.insertNth (α := fun _ ↦ ℂ) i 1 (affineChart i x)

private theorem normalizedRep_self (i : Fin 3) (x : ℙ ℂ (Fin 3 → ℂ)) : normalizedRep i x i = 1 := by
  simp [normalizedRep]

private theorem normalizedRep_ne_zero (i : Fin 3) (x : ℙ ℂ (Fin 3 → ℂ)) : normalizedRep i x ≠ 0 :=
  Fin.insertNth_ne_zero_of_ne_zero one_ne_zero

/-- The local equations of the variety on the product of the standard affine opens of `i`, `j`
and `k`: the incidence equations evaluated on the normalized homogeneous coordinates. -/
private noncomputable def localEquations (i j k : Fin 3)
    (p : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)) : Fin 3 → ℂ :=
  incidenceMap (normalizedRep i p.1, normalizedRep j p.2.1, normalizedRep k p.2.2)

/-- **The local equations of the variety.** On the product of the standard affine opens of `i`,
`j` and `k`, where the points have homogeneous coordinates `a`, `b`, `c` normalized by
`a i = b j = c k = 1`, the variety is cut out by `a 2 = 0`, `b ⬝ a = 0` and `b ⬝ c = 0`. -/
theorem mem_variety_iff_of_mem_affineOpen {i j k : Fin 3}
    {p : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)}
    (hp : p ∈ affineOpen i ×ˢ affineOpen j ×ˢ affineOpen k) :
    p ∈ variety ↔
      Fin.insertNth (α := fun _ ↦ ℂ) i 1 (affineChart i p.1) 2 = 0 ∧
      Fin.insertNth (α := fun _ ↦ ℂ) j 1 (affineChart j p.2.1) ⬝ᵥ
        Fin.insertNth (α := fun _ ↦ ℂ) i 1 (affineChart i p.1) = 0 ∧
      Fin.insertNth (α := fun _ ↦ ℂ) j 1 (affineChart j p.2.1) ⬝ᵥ
        Fin.insertNth (α := fun _ ↦ ℂ) k 1 (affineChart k p.2.2) = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := hp
  have hp' : p =
      (mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) i 1 (affineChart i p.1))
          (Fin.insertNth_ne_zero_of_ne_zero one_ne_zero),
       mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) j 1 (affineChart j p.2.1))
          (Fin.insertNth_ne_zero_of_ne_zero one_ne_zero),
       mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) k 1 (affineChart k p.2.2))
          (Fin.insertNth_ne_zero_of_ne_zero one_ne_zero)) := by
    rw [mk_insertNth_affineChart h₁, mk_insertNth_affineChart h₂, mk_insertNth_affineChart h₃]
  conv_lhs => rw [hp']
  rw [mk_mem_variety_iff]

private theorem mem_variety_iff_localEquations_eq_zero {i j k : Fin 3}
    {p : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)}
    (hp : p ∈ affineOpen i ×ˢ affineOpen j ×ˢ affineOpen k) :
    p ∈ variety ↔ localEquations i j k p = 0 := by
  rw [mem_variety_iff_of_mem_affineOpen hp, localEquations, incidenceMap_eq_zero_iff]
  simp only [normalizedRep]

private theorem contMDiffOn_localEquations (i j k : Fin 3) :
    ContMDiffOn (𝓘(ℂ, Fin 2 → ℂ).prod (𝓘(ℂ, Fin 2 → ℂ).prod 𝓘(ℂ, Fin 2 → ℂ)))
      𝓘(ℂ, Fin 3 → ℂ) ω (localEquations i j k) (affineOpen i ×ˢ affineOpen j ×ˢ affineOpen k) := by
  refine contDiff_incidenceMap.contMDiff.comp_contMDiffOn
    (ContMDiffOn.prodMk_space ?_ (ContMDiffOn.prodMk_space ?_ ?_))
  · exact (contMDiffOn_insertNth_affineChart i ω).comp contMDiff_fst.contMDiffOn fun _ hp ↦ hp.1
  · exact (contMDiffOn_insertNth_affineChart j ω).comp
      (contMDiff_fst.comp contMDiff_snd).contMDiffOn fun _ hp ↦ hp.2.1
  · exact (contMDiffOn_insertNth_affineChart k ω).comp
      (contMDiff_snd.comp contMDiff_snd).contMDiffOn fun _ hp ↦ hp.2.2

/-! ### Regularity of the local equations -/

/-- The right inverse of `exists_incidenceMap_comp_eq_id` when `b` vanishes outside `e₂`, so that
`j = 2`: move `a` along `e₂`, `b` along `e_i` and `c` along `e₂`. -/
private theorem exists_incidenceMap_comp_eq_id_of_two {a b c : Fin 3 → ℂ} {i k : Fin 3}
    (hi2 : i ≠ 2) (hk2 : k ≠ 2) (hai : a i = 1) (hb2 : b 2 = 1) (hck : c k = 1) (ha : a 2 = 0)
    (hba : b ⬝ᵥ a = 0) (hbc : b ⬝ᵥ c = 0) :
    ∃ σ : (Fin 3 → ℂ) → (Fin 3 → ℂ) × (Fin 3 → ℂ) × (Fin 3 → ℂ), ContDiff ℂ ω σ ∧
      σ 0 = (a, b, c) ∧ ∀ t, (σ t).1 i = 1 ∧ (σ t).2.1 2 = 1 ∧ (σ t).2.2 k = 1 ∧
        incidenceMap (σ t) = t := by
  refine ⟨fun t ↦ (a + t 0 • Pi.single 2 1, b + (t 1 - t 0) • Pi.single i 1,
    c + (t 2 - (t 1 - t 0) * c i) • Pi.single 2 1), by fun_prop, by simp, fun t ↦ ?_⟩
  refine ⟨by simp [Pi.single_eq_of_ne hi2, hai], by simp [Pi.single_eq_of_ne hi2.symm, hb2],
    by simp [Pi.single_eq_of_ne hk2, hck], ?_⟩
  ext s
  fin_cases s <;>
    simp [incidenceMap, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      dotProduct_single, single_dotProduct, Pi.single_eq_of_ne hi2.symm, hba, hbc, hai, hb2, ha]

/-- The right inverse of `exists_incidenceMap_comp_eq_id` when `b o ≠ 0` for the coordinate `o` of
`{0, 1}` other than `i`: move `a` along `e₂` and `e_o`, and `c` along some `e_r` with `r ≠ k` and
`b r ≠ 0`. -/
private theorem exists_incidenceMap_comp_eq_id_of_ne_zero {a b c : Fin 3 → ℂ} {i j k o : Fin 3}
    (hi2 : i ≠ 2) (hoi : o ≠ i) (ho2 : o ≠ 2) (hbo : b o ≠ 0) (hai : a i = 1) (hbj : b j = 1)
    (hck : c k = 1) (ha : a 2 = 0) (hba : b ⬝ᵥ a = 0) (hbc : b ⬝ᵥ c = 0) :
    ∃ σ : (Fin 3 → ℂ) → (Fin 3 → ℂ) × (Fin 3 → ℂ) × (Fin 3 → ℂ), ContDiff ℂ ω σ ∧
      σ 0 = (a, b, c) ∧ ∀ t, (σ t).1 i = 1 ∧ (σ t).2.1 j = 1 ∧ (σ t).2.2 k = 1 ∧
        incidenceMap (σ t) = t := by
  -- A coordinate `r ≠ k` with `b r ≠ 0`: otherwise `b ⬝ c = b k`, so `b = 0`.
  obtain ⟨r, hrk, hbr⟩ : ∃ r, r ≠ k ∧ b r ≠ 0 := by
    by_contra! h
    have hbk : b k = 0 := by
      rw [dotProduct, Finset.sum_eq_single k (fun r _ hr ↦ by simp [h r hr]) (by simp),
        hck, mul_one] at hbc
      exact hbc
    exact hbo (if hok : o = k then hok ▸ hbk else h o hok)
  refine ⟨fun t ↦ (a + t 0 • Pi.single 2 1 + ((t 1 - t 0 * b 2) / b o) • Pi.single o 1, b,
    c + (t 2 / b r) • Pi.single r 1), by fun_prop, by simp, fun t ↦ ?_⟩
  refine ⟨by simp [Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hoi.symm, hai], hbj,
    by simp [Pi.single_eq_of_ne hrk.symm, hck], ?_⟩
  ext s
  fin_cases s <;>
    simp [incidenceMap, dotProduct_add, dotProduct_smul, dotProduct_single,
      Pi.single_eq_of_ne ho2.symm, hba, hbc, ha, div_mul_cancel₀ _ hbo, div_mul_cancel₀ _ hbr]

/-- At a point of the variety, the incidence equations admit an affine right inverse through the
normalized coordinates `(a, b, c)` which keeps the normalized entries `a i`, `b j`, `c k` equal to
`1`. -/
private theorem exists_incidenceMap_comp_eq_id {a b c : Fin 3 → ℂ} {i j k : Fin 3}
    (hai : a i = 1) (hbj : b j = 1) (hck : c k = 1) (ha : a 2 = 0) (hba : b ⬝ᵥ a = 0)
    (hbc : b ⬝ᵥ c = 0) :
    ∃ σ : (Fin 3 → ℂ) → (Fin 3 → ℂ) × (Fin 3 → ℂ) × (Fin 3 → ℂ), ContDiff ℂ ω σ ∧
      σ 0 = (a, b, c) ∧ ∀ t, (σ t).1 i = 1 ∧ (σ t).2.1 j = 1 ∧ (σ t).2.2 k = 1 ∧
        incidenceMap (σ t) = t := by
  have hi2 : i ≠ 2 := by
    rintro rfl
    simp [hai] at ha
  -- The coordinate `o` of `{0, 1}` other than `i`, so that `i`, `o`, `2` are all coordinates.
  obtain ⟨o, hoi, ho2, hio⟩ :
      ∃ o : Fin 3, o ≠ i ∧ o ≠ 2 ∧ (i = 0 ∧ o = 1 ∨ i = 1 ∧ o = 0) := by
    fin_cases i
    · exact ⟨1, by decide, by decide, by decide⟩
    · exact ⟨0, by decide, by decide, by decide⟩
    · exact absurd rfl hi2
  by_cases hbo : b o = 0
  · -- Then `b ⬝ a = b i`, so `b` vanishes outside `e₂`.
    have hsum (u : Fin 3 → ℂ) : b ⬝ᵥ u = b i * u i + b o * u o + b 2 * u 2 := by
      rw [dotProduct, Fin.sum_univ_three]
      rcases hio with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
    have hbi : b i = 0 := by simpa [hsum, hai, hbo, ha] using hba
    -- `b` vanishes at `i` and `o`, so `b j = b ⬝ e_j = b 2 * e_j 2` forces `j = 2`.
    obtain rfl : j = 2 := by
      by_contra hj2
      simpa [dotProduct_single, hbj, hbi, hbo, Pi.single_eq_of_ne (Ne.symm hj2)] using
        hsum (Pi.single j 1)
    have hc2 : c 2 = 0 := by simpa [hsum, hbi, hbo, hbj] using hbc
    have hk2 : k ≠ 2 := by
      rintro rfl
      simp [hck] at hc2
    exact exists_incidenceMap_comp_eq_id_of_two hi2 hk2 hai hbj hck ha hba hbc
  · exact exists_incidenceMap_comp_eq_id_of_ne_zero hi2 hoi ho2 hbo hai hbj hck ha hba hbc

/-- The normalized coordinates read in the three standard affine charts: the map
`(a, b, c) ↦ ([a], [b], [c])` written through the charts of `i`, `j` and `k`, which only sees the
entries of `a`, `b`, `c` other than the `i`-th, `j`-th and `k`-th. -/
private noncomputable def chartsSymm (i j k : Fin 3)
    (q : (Fin 3 → ℂ) × (Fin 3 → ℂ) × (Fin 3 → ℂ)) :
    ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) :=
  ((affineChart i).symm (Fin.removeNth i q.1), (affineChart j).symm (Fin.removeNth j q.2.1),
    (affineChart k).symm (Fin.removeNth k q.2.2))

private theorem contMDiff_chartsSymm (i j k : Fin 3) :
    ContMDiff 𝓘(ℂ, (Fin 3 → ℂ) × (Fin 3 → ℂ) × (Fin 3 → ℂ))
      (𝓘(ℂ, Fin 2 → ℂ).prod (𝓘(ℂ, Fin 2 → ℂ).prod 𝓘(ℂ, Fin 2 → ℂ))) ω (chartsSymm i j k) := by
  have hremove (l : Fin 3) : ContDiff ℂ ω (Fin.removeNth (α := fun _ ↦ ℂ) l) :=
    contDiff_pi.2 fun s ↦ contDiff_apply ℂ (fun _ ↦ ℂ) (l.succAbove s)
  refine ContMDiff.prodMk ?_ (ContMDiff.prodMk ?_ ?_)
  · exact (contMDiff_affineChart_symm i ω).comp
      ((hremove i).comp contDiff_fst).contMDiff
  · exact (contMDiff_affineChart_symm j ω).comp
      ((hremove j).comp (contDiff_fst.comp contDiff_snd)).contMDiff
  · exact (contMDiff_affineChart_symm k ω).comp
      ((hremove k).comp (contDiff_snd.comp contDiff_snd)).contMDiff

/-- At every point of the variety in the product of the standard affine opens of `i`, `j` and `k`,
the local equations are regular. -/
private theorem isRegularPoint_localEquations {i j k : Fin 3}
    {p : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)}
    (hU : p ∈ affineOpen i ×ˢ affineOpen j ×ˢ affineOpen k) (hp : p ∈ variety) :
    IsRegularPoint (𝓘(ℂ, Fin 2 → ℂ).prod (𝓘(ℂ, Fin 2 → ℂ).prod 𝓘(ℂ, Fin 2 → ℂ)))
      𝓘(ℂ, Fin 3 → ℂ) (localEquations i j k) p := by
  have h0 := (mem_variety_iff_localEquations_eq_zero hU).1 hp
  rw [localEquations, incidenceMap_eq_zero_iff] at h0
  obtain ⟨ha, hba, hbc⟩ := h0
  obtain ⟨σ, hσ, hσ0, hσt⟩ := exists_incidenceMap_comp_eq_id (normalizedRep_self i p.1)
    (normalizedRep_self j p.2.1) (normalizedRep_self k p.2.2) ha hba hbc
  have hp' : chartsSymm i j k (σ 0) = p := by
    obtain ⟨p₁, p₂, p₃⟩ := p
    obtain ⟨h₁, h₂, h₃⟩ := hU
    simp only [hσ0, chartsSymm, normalizedRep, Fin.removeNth_insertNth]
    rw [(affineChart i).left_inv (by rwa [affineChart_source]),
      (affineChart j).left_inv (by rwa [affineChart_source]),
      (affineChart k).left_inv (by rwa [affineChart_source])]
  have hU' : affineOpen i ×ˢ affineOpen j ×ˢ affineOpen k ∈ 𝓝 p :=
    ((isOpen_affineOpen i).prod ((isOpen_affineOpen j).prod (isOpen_affineOpen k))).mem_nhds hU
  rw [← hp']
  refine isRegularPoint_of_comp_eventuallyEq_id (y := 0) ?_
    (((contMDiff_chartsSymm i j k).comp hσ.contMDiff).mdifferentiableAt (by simp))
    (Filter.Eventually.of_forall fun t ↦ ?_)
  · rw [comp_apply, hp']
    exact ((contMDiffOn_localEquations i j k).contMDiffAt hU').mdifferentiableAt (by simp)
  · obtain ⟨h₁, h₂, h₃, ht⟩ := hσt t
    simp only [comp_apply, localEquations, chartsSymm, normalizedRep,
      insertNth_affineChart_affineChart_symm_removeNth h₁,
      insertNth_affineChart_affineChart_symm_removeNth h₂,
      insertNth_affineChart_affineChart_symm_removeNth h₃, id_eq]
    exact ht

/-! ### The variety as a complex submanifold -/

/-- **The word `121` Bott–Samelson variety is a complex submanifold.** It is a three-dimensional
complex analytic submanifold of `ℂP² × ℂP² × ℂP²`, for any linear coordinates `e` of the model
space `ℂ⁶` of the product. -/
theorem isMAnalyticSubmanifold_variety
    (e : ((Fin 2 → ℂ) × (Fin 2 → ℂ) × (Fin 2 → ℂ)) ≃L[ℂ] Fin 6 → ℂ) :
    IsMAnalyticSubmanifold (𝓘(ℂ, Fin 2 → ℂ).prod (𝓘(ℂ, Fin 2 → ℂ).prod 𝓘(ℂ, Fin 2 → ℂ))) e 3
      variety := by
  rw [isMAnalyticSubmanifold_iff_locally_eq_zero]
  refine ⟨variety_nonempty, by norm_num, fun p _ ↦ ?_⟩
  obtain ⟨i, hi⟩ := exists_mem_affineOpen p.1
  obtain ⟨j, hj⟩ := exists_mem_affineOpen p.2.1
  obtain ⟨k, hk⟩ := exists_mem_affineOpen p.2.2
  exact ⟨_, (isOpen_affineOpen i).prod ((isOpen_affineOpen j).prod (isOpen_affineOpen k)),
    ⟨hi, hj, hk⟩, localEquations i j k, contMDiffOn_localEquations i j k,
    fun q hq ↦ mem_variety_iff_localEquations_eq_zero hq,
    fun q hq hq0 ↦ isRegularPoint_localEquations hq
      ((mem_variety_iff_localEquations_eq_zero hq).2 hq0)⟩

/-- The word `121` Bott–Samelson variety is closed in `ℂP² × ℂP² × ℂP²`. -/
theorem isClosed_variety : IsClosed variety := by
  refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun p hp ↦ ?_)
  obtain ⟨i, hi⟩ := exists_mem_affineOpen p.1
  obtain ⟨j, hj⟩ := exists_mem_affineOpen p.2.1
  obtain ⟨k, hk⟩ := exists_mem_affineOpen p.2.2
  have hU := (isOpen_affineOpen (K := ℂ) i).prod
    ((isOpen_affineOpen (K := ℂ) j).prod (isOpen_affineOpen (K := ℂ) k))
  refine ⟨_ ∩ localEquations i j k ⁻¹' {0}ᶜ, fun q hq ↦ ?_,
    (contMDiffOn_localEquations i j k).continuousOn.isOpen_inter_preimage hU
      isOpen_compl_singleton,
    ⟨⟨hi, hj, hk⟩, ?_⟩⟩
  · exact fun hq' ↦ hq.2 ((mem_variety_iff_localEquations_eq_zero hq.1).1 hq')
  · exact fun h ↦ hp ((mem_variety_iff_localEquations_eq_zero ⟨hi, hj, hk⟩).2 h)

/-- The word `121` Bott–Samelson variety is compact. -/
theorem isCompact_variety : IsCompact variety :=
  isClosed_variety.isCompact

/-! ### The complex manifold structure of the variety -/

/-- The variety carries a complex analytic manifold structure, modelled on `ℂ³`, for which its
inclusion into `ℂP² × ℂP² × ℂP²` is an analytic embedding. -/
theorem exists_isSmoothEmbedding_subtypeVal_variety :
    ∃ C : ChartedSpace (Fin 3 → ℂ) variety, letI := C
      IsManifold 𝓘(ℂ, Fin 3 → ℂ) ω variety ∧
        Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin 3 → ℂ)
          (𝓘(ℂ, Fin 2 → ℂ).prod (𝓘(ℂ, Fin 2 → ℂ).prod 𝓘(ℂ, Fin 2 → ℂ))) ω
          (Subtype.val : variety → ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)) :=
  (isMAnalyticSubmanifold_variety
    (ContinuousLinearEquiv.ofFinrankEq (by simp))).exists_isSmoothEmbedding

/-- **The atlas of the variety**, modelled on `ℂ³`: an atlas for which the inclusion into
`ℂP² × ℂP² × ℂP²` is an analytic embedding. Any two such atlases have the same analytic maximal
atlas, since a chart of one is analytic for the other through the embedding. -/
@[instance_reducible]
noncomputable def varietyChartedSpace : ChartedSpace (Fin 3 → ℂ) variety :=
  exists_isSmoothEmbedding_subtypeVal_variety.choose

noncomputable instance instChartedSpaceVariety : ChartedSpace (Fin 3 → ℂ) variety :=
  varietyChartedSpace

/-- **The variety is a complex analytic threefold**: a `C^r` manifold over `ℂ` for every `r`,
including `ω`. -/
instance instIsManifoldVariety (r : ℕ∞ω) : IsManifold 𝓘(ℂ, Fin 3 → ℂ) r variety :=
  exists_isSmoothEmbedding_subtypeVal_variety.choose_spec.1.of_le le_top

/-- **The underlying real manifold of the variety**: with the same charts, a real `C^r` manifold
modelled on `ℂ³` for every `r`. -/
instance instIsManifoldRealVariety (r : ℕ∞ω) : IsManifold 𝓘(ℝ, Fin 3 → ℂ) r variety :=
  (instIsManifoldVariety r).restrictScalars ℝ

instance instCompactSpaceVariety : CompactSpace variety :=
  isCompact_iff_compactSpace.1 isCompact_variety

/-- **The variety is an embedded complex submanifold of `ℂP² × ℂP² × ℂP²`**: its inclusion is a
`C^r` embedding for every `r`, analytic for `r = ω`. -/
theorem isSmoothEmbedding_subtypeVal_variety (r : ℕ∞ω) :
    Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin 3 → ℂ)
      (𝓘(ℂ, Fin 2 → ℂ).prod (𝓘(ℂ, Fin 2 → ℂ).prod 𝓘(ℂ, Fin 2 → ℂ))) r
      (Subtype.val : variety → ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)) :=
  exists_isSmoothEmbedding_subtypeVal_variety.choose_spec.2.of_le le_top

/-- **The underlying real embedding of the variety.** Its inclusion into `ℂP² × ℂP² × ℂP²` is a
`C^r` embedding of the underlying real manifolds, for every `r`. -/
theorem isSmoothEmbedding_subtypeVal_variety_real (r : ℕ∞ω) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 3 → ℂ)
      (𝓘(ℝ, Fin 2 → ℂ).prod (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 2 → ℂ))) r
      (Subtype.val : variety → ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 3 → ℂ)) := by
  simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
    ((isSmoothEmbedding_iff_isSmoothEmbedding_restrictScalars_and_mdifferentiable (by simp)).1
      (isSmoothEmbedding_subtypeVal_variety ω)).1.of_le le_top

end TauCeti.BottSamelson
