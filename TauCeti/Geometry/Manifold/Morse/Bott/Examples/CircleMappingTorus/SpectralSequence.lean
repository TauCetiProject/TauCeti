/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.CircleMappingTorus.Basic
public import TauCeti.Geometry.Manifold.Morse.Bott.FirstDifferential
public import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
public import TauCeti.Data.Int.Interval

/-!
# The critical-value spectral sequence of the torus model of `cos θ`

The finite Bott model `TauCeti.BottChainData.circleMappingTorus` of the height function `cos θ` on
the mapping torus of a circle map has two critical circles: the minimum circle `C₀ = {θ = π}`, of
value `-1` and negative-normal rank `0`, and the maximum circle `C₁ = {θ = 0}`, of value `1` and
rank `1`, whose negative line has monodromy `u = ±1`. The torus with a symmetric metric is `u = 1`,
the Klein bottle is `u = -1`. This file computes the spectral sequence of the filtration of its
Bott complex by critical values (`TauCeti.BottChainData.spectralSequence`).

The filtration only sees the order of the critical values, so the value of a circle is replaced by
its *level*, `0` for `C₀` and `1` for `C₁`, and the cut values `q - 1` put the circle of level `q`
in the `q`th band. As in `CochainComplex.spectralSequence`, the first page is the page numbered
`2`, and the object at `(p, q)` lies in the band `q` and in total degree `n = -(p + q)`. In the
classical homological indexing `Eʳ_(s,t)`, with `s` the level, `s + t` the total degree and `Eʳ`
the page numbered `r + 1`, the position `(p, q)` is `(s, t) = (q, -p - 2q)`.

* **Degeneration.** For every monodromy `u`, every differential vanishes from the first page on
  (`TauCeti.BottChainData.circleMappingTorusSpectralSequence_degeneratesAt`), so `E¹ = E^∞`
  (`TauCeti.BottChainData.circleMappingTorusPageXIso`). The first differential is the connecting
  map of the two bands, which sends the class of a cycle on `C₁` to the class of the part of its
  Bott differential on `C₀`; that part vanishes, as the two trajectory families from `C₁` to `C₀`
  cancel already on chains. Every later differential changes the band by at least two.
* **The first page of the torus.** For `u = 1` the cellular boundaries vanish, so the first page
  is the module of cellular chains of the bands
  (`TauCeti.BottChainData.spectralSequenceFirstPageXIsoX`). It is `R` at the positions
  `(0, 0)` and `(-1, 0)` of the vertex and the edge of `C₀` and at the positions `(-2, 1)` and
  `(-3, 1)` of the vertex and the edge of `C₁`, by the coefficient of that cell
  (`TauCeti.BottChainData.circleMappingTorusFirstPageEquiv`), and it vanishes elsewhere, for every
  `u` (`TauCeti.BottChainData.isZero_circleMappingTorusSpectralSequence_page_two_X`). In the
  homological indexing these are `E¹_(0,0) = E¹_(0,1) = E¹_(1,0) = E¹_(1,1) = R`, the homology
  `H_*(C₀) = R, R` in total degrees `0, 1` and the shifted homology `H_*(C₁) = R, R` in total
  degrees `1, 2`. So the first differential vanishes on the component homology, and `E² = E^∞`
  is the same grid (`TauCeti.BottChainData.circleMappingTorusPageEquiv`).
* **The abutment.** The spectral sequence converges to the homology of the Bott complex
  (`TauCeti.BottChainData.spectralSequencePageXIsoGraded`): the object at `(p, q)` of a late page
  is the graded piece `F_(q+1) / F_q` of the critical-value filtration of the homology in total
  degree `-(p + q)`. For the torus the graded pieces are `R` at the four positions above and zero
  elsewhere (`TauCeti.BottChainData.circleMappingTorusGradedEquiv`,
  `TauCeti.BottChainData.isZero_circleMappingTorusGraded`): `H₀` is the point class of `C₀`,
  `H₁` is filtered with `F₁ H₁ = R`, the class of `C₀`, and `H₁ / F₁ H₁ = R`, the class of the
  unstable circle of the vertex of `C₁`, and `H₂ = H₂ / F₁ H₂ = R` is the fundamental class, the
  unstable flowout of `C₁`. This recovers `H₀ = R`, `H₁ = R²` and `H₂ = R`, computed directly in
  `TauCeti.Geometry.Manifold.Morse.Bott.Examples.CircleMappingTorus.Basic`, with the extension
  data of the filtration kept rather than split.

## Main definitions

* `TauCeti.BottChainData.circleMappingTorusSpectralSequence`: the critical-value spectral sequence
  of the model.
* `TauCeti.BottChainData.circleMappingTorusFirstPageEquiv`,
  `TauCeti.BottChainData.circleMappingTorusPageEquiv`: for the torus, the first page and every
  later page are `R` at the positions of the four cells, by the coefficient of the cell.
* `TauCeti.BottChainData.circleMappingTorusGradedEquiv`: for the torus, the graded pieces of the
  critical-value filtration of the homology are `R` at the positions of the four cells.

## Main results

* `TauCeti.BottChainData.circleMappingTorusSpectralSequence_degeneratesAt`: every differential
  vanishes, for every monodromy.
* `TauCeti.BottChainData.isZero_circleMappingTorusSpectralSequence_page_X`,
  `TauCeti.BottChainData.isZero_circleMappingTorusGraded`: the pages and the graded pieces vanish
  off the positions of the four cells.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.4 (the filtrations of the Morse–Bott complex and their
  spectral sequences).
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 2.2 (the spectral sequence of a filtered complex).
-/

public section

open CategoryTheory Limits HomologicalComplex Set

namespace TauCeti

namespace BottChainData

variable {R : Type*} [Ring R] (u : ℤˣ)

/-- The band `(C - 1, C]` of the level of the circle `C` contains only `C`. -/
theorem circleMappingTorus_mem_band_iff_eq (C D : Fin 2) :
    (((D : ℕ) : ℤ) : ℝ) ∈ Ioc ((((C : ℕ) : ℤ) : ℝ) - 1) (((((C : ℕ) : ℤ) + 1 : ℤ) : ℝ) - 1) ↔
      D = C := by
  rw [intCast_mem_Ioc_sub_one_add_one_sub_one_iff, Nat.cast_inj, Fin.val_inj]

variable (R) in
/-- **The critical-value spectral sequence of the model** of `cos θ` on the mapping torus with
monodromy `u`, for the levels `0` of `C₀` and `1` of `C₁` and the cut values `q - 1`. -/
noncomputable abbrev circleMappingTorusSpectralSequence :=
  (circleMappingTorus R u).spectralSequence (fun C ↦ (((C : ℕ) : ℤ) : ℝ))
    (fun C D _ ↦ circleMappingTorus_pushforward u C D) (S := fun _ ↦ sphereCellGrading R R R 1)
    (circleMappingTorus_boundary_mem u) (circleMappingTorus_pushforward_mem u)
    (monotone_intCast_sub 1)

/-- **The first page of the model vanishes off the positions of the four cells**: `(0, 0)` and
`(-1, 0)`, the vertex and the edge of `C₀`, and `(-2, 1)` and `(-3, 1)`, the vertex and the edge of
`C₁`. This holds for every monodromy `u`. -/
theorem isZero_circleMappingTorusSpectralSequence_page_two_X (pq : ℤ × ℤ) (h₀ : pq ≠ (0, 0))
    (h₁ : pq ≠ (-1, 0)) (h₂ : pq ≠ (-2, 1)) (h₃ : pq ≠ (-3, 1)) :
    IsZero (((circleMappingTorusSpectralSequence R u).page 2).X pq) := by
  refine IsZero.of_iso (ShortComplex.isZero_homology_of_isZero_X₂ _ ?_)
    ((circleMappingTorus R u).spectralSequenceFirstPageXIso _ _ _ _ _ pq _ (neg_neg _).symm)
  refine (circleMappingTorus R u).isZero_chainComplexOn_X _ _ (circleMappingTorus_boundary_mem u)
    (circleMappingTorus_pushforward_mem u) fun C hC ↦ ?_
  rw [intCast_mem_Ioc_sub_one_add_one_sub_one_iff] at hC
  obtain ⟨p, q⟩ := pq
  simp only [ne_eq, Prod.mk.injEq] at h₀ h₁ h₂ h₃ hC
  refine sphereCellGrading_eq_bot ?_ ?_ <;> fin_cases C <;> simp at hC ⊢ <;> omega

/-- The first page of the model vanishes outside the bands `0` and `1` of the two circles. -/
theorem isZero_circleMappingTorusSpectralSequence_page_two_X_of_snd_ne (pq : ℤ × ℤ)
    (h : pq.2 ≠ 0 ∧ pq.2 ≠ 1) :
    IsZero (((circleMappingTorusSpectralSequence R u).page 2).X pq) :=
  isZero_circleMappingTorusSpectralSequence_page_two_X u pq
    (by rintro rfl; simp at h) (by rintro rfl; simp at h) (by rintro rfl; simp at h)
    (by rintro rfl; simp at h)

/-- **The first differential of the model vanishes.** It is the connecting map from the band of
`C₁` to that of `C₀`, which sends the class of a cycle on `C₁` to the class of the part of its Bott
differential on `C₀`; there are no trajectory correspondences, and the internal boundary of `C₀`
does not see a chain on `C₁`, so that part vanishes. -/
private theorem circleMappingTorusSpectralSequence_page_two_d_one (p : ℤ) :
    ((circleMappingTorusSpectralSequence R u).page 2).d (p, 0 + 1) (p + 2, 0) = 0 := by
  set B := circleMappingTorus R u
  have hn : p + (0 + 1) = -(-p - 2 + 1) := by ring
  set e := B.spectralSequenceFirstPageXIso _ (fun C D _ ↦ circleMappingTorus_pushforward u C D)
    (circleMappingTorus_boundary_mem u) (circleMappingTorus_pushforward_mem u)
    (monotone_intCast_sub 1) (p, 0 + 1) (-p - 2 + 1) hn
  set e' := B.spectralSequenceFirstPageXIso _ (fun C D _ ↦ circleMappingTorus_pushforward u C D)
    (circleMappingTorus_boundary_mem u) (circleMappingTorus_pushforward_mem u)
    (monotone_intCast_sub 1) (p + 2, 0) (-p - 2) (by dsimp; lia)
  ext x
  -- write `x` as the class of a cycle `z` of the band of `C₁`
  set π := (B.complexOn _ (fun C D _ ↦ circleMappingTorus_pushforward u C D)
    (circleMappingTorus_boundary_mem u) (circleMappingTorus_pushforward_mem u)
    (Ioc (((0 + 1 : ℤ) : ℝ) - 1) (((0 + 1 + 1 : ℤ) : ℝ) - 1))).homologyπ (-p - 2 + 1)
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective π).1 inferInstance (e.hom.hom x)
  have hx : x = e.inv.hom (π.hom z) := by
    rw [hz, ← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
  -- the part on `C₀` of the Bott differential of `z` is the zero cycle
  have hd := B.spectralSequence_first_page_d_homologyπ _
    (fun C D _ ↦ circleMappingTorus_pushforward u C D) (circleMappingTorus_boundary_mem u)
    (circleMappingTorus_pushforward_mem u) (monotone_intCast_sub 1) p 0 (-p - 2) hn z 0 (by
      rw [map_zero]
      refine funext fun D ↦ ?_
      rw [restrictProj_apply]
      split_ifs with hD
      · rw [intCast_mem_Ioc_sub_one_add_one_sub_one_iff] at hD
        obtain rfl : D = 0 := Fin.ext (by simpa using hD)
        exact (differential_circleMappingTorus_apply_zero u _).symm
      · rfl)
  rw [map_zero] at hd
  rw [ModuleCat.hom_zero, LinearMap.zero_apply]
  refine (ModuleCat.mono_iff_injective e'.hom).1 inferInstance ?_
  rw [map_zero, hx]
  exact hd

/-- **The spectral sequence of the model degenerates at the first page**, for every monodromy `u`:
every differential of every page vanishes. The first differential vanishes because the part on
`C₀` of the Bott differential of a chain on `C₁` vanishes, and every later differential changes the
band by at least two, while the first page lives in the bands `0` and `1`. -/
theorem circleMappingTorusSpectralSequence_degeneratesAt :
    (circleMappingTorusSpectralSequence R u).DegeneratesAt 2 := by
  refine ((circleMappingTorusSpectralSequence R u).degeneratesAt_iff 2 le_rfl).2
    fun r hr pq pq' ↦ ?_
  by_cases hrel : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel pq pq'
  · obtain ⟨p, q⟩ := pq
    simp only [ComplexShape.up', Prod.mk_add_mk] at hrel
    subst hrel
    obtain rfl | hr' := eq_or_lt_of_le hr
    · by_cases hq : q = 1
      · subst hq
        have h := circleMappingTorusSpectralSequence_page_two_d_one (R := R) u p
        rw [zero_add] at h
        simpa using h
      · refine (circleMappingTorusSpectralSequence R u).page_d_eq_zero_of_le le_rfl ?_ 2 le_rfl
        by_cases hq₀ : q = 0
        · exact Or.inr (isZero_circleMappingTorusSpectralSequence_page_two_X_of_snd_ne u _
            (by simp only; omega))
        · exact Or.inl
            (isZero_circleMappingTorusSpectralSequence_page_two_X_of_snd_ne u _ ⟨hq₀, hq⟩)
    · refine (circleMappingTorusSpectralSequence R u).page_d_eq_zero_of_le le_rfl ?_ r hr
      by_cases hq : q = 0 ∨ q = 1
      · exact Or.inr (isZero_circleMappingTorusSpectralSequence_page_two_X_of_snd_ne u _
          (by simp only; omega))
      · exact Or.inl (isZero_circleMappingTorusSpectralSequence_page_two_X_of_snd_ne u _
          (by simp only; omega))
  · exact HomologicalComplex.shape _ _ _ hrel

variable (R) in
/-- **`E¹ = E^∞` for the model.** On every page `r ≥ 2` the object at `(p, q)` is that of the first
page (numbered `2`), since every differential vanishes. -/
noncomputable def circleMappingTorusPageXIso (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) :
    ((circleMappingTorusSpectralSequence R u).page r).X pq ≅
      ((circleMappingTorusSpectralSequence R u).page 2).X pq :=
  ((circleMappingTorusSpectralSequence R u).pageXIsoOfStabilises pq 2 le_rfl
    ((circleMappingTorusSpectralSequence_degeneratesAt u).stabilisesAt pq) r hr).symm

/-- **Every page of the model vanishes off the positions of the four cells.** -/
theorem isZero_circleMappingTorusSpectralSequence_page_X (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ)
    (h₀ : pq ≠ (0, 0)) (h₁ : pq ≠ (-1, 0)) (h₂ : pq ≠ (-2, 1)) (h₃ : pq ≠ (-3, 1)) :
    IsZero (((circleMappingTorusSpectralSequence R u).page r).X pq) :=
  (circleMappingTorusSpectralSequence R u).isZero_page_X_of_le le_rfl
    (isZero_circleMappingTorusSpectralSequence_page_two_X u pq h₀ h₁ h₂ h₃) r hr

/-! ### The torus -/

variable (R) in
/-- **The first page of the torus model** at `(p, q)`, with `p + q = -n`, is the module of
cellular chains of total degree `n` on the circle of level `q`: the cellular boundaries vanish, and
the band of a circle contains no other circle. -/
noncomputable def circleMappingTorusFirstPageXIsoX (pq : ℤ × ℤ) (n : ℤ) (hn : pq.1 + pq.2 = -n) :
    ((circleMappingTorusSpectralSequence R 1).page 2).X pq ≅
      ((circleMappingTorus R 1).complexOn (fun C ↦ (((C : ℕ) : ℤ) : ℝ))
        (fun C D _ ↦ circleMappingTorus_pushforward 1 C D) (circleMappingTorus_boundary_mem 1)
        (circleMappingTorus_pushforward_mem 1)
        (Ioc ((pq.2 : ℝ) - 1) (((pq.2 + 1 : ℤ) : ℝ) - 1))).X n :=
  (circleMappingTorus R 1).spectralSequenceFirstPageXIsoX _
    (fun C D _ ↦ circleMappingTorus_pushforward 1 C D) (circleMappingTorus_boundary_mem 1)
    (circleMappingTorus_pushforward_mem 1) (monotone_intCast_sub 1)
    circleMappingTorus_one_boundary_eq_zero pq n hn
    (intCast_eq_intCast_of_mem_Ioc_sub_one (fun C : Fin 2 ↦ ((C : ℕ) : ℤ)) pq.2)

variable (R) in
/-- **The first page of the torus model at a cell.** At the position `pq = (-n - C, C)` of the cell
`i` (the vertex for `i = 0`, the edge for `i = 1`) of the circle `C`, in total degree
`n = i + λ_C`, the first page is `R`, by the coefficient of that cell. -/
noncomputable def circleMappingTorusFirstPageEquiv (C i : Fin 2) (pq : ℤ × ℤ) (n : ℤ)
    (hn : n = (i : ℤ) + (C : ℤ)) (hpq : pq = (-n - (C : ℤ), (C : ℤ))) :
    ((circleMappingTorusSpectralSequence R 1).page 2).X pq ≃ₗ[R] R :=
  (circleMappingTorusFirstPageXIsoX R pq n (by rw [hpq]; ring)).toLinearEquiv ≪≫ₗ
    (circleMappingTorus R 1).restrictTotalDegreeEquiv _ _ (C := C)
      (by subst hpq; exact circleMappingTorus_mem_band_iff_eq C) (j := i) (by simp [hn]) ≪≫ₗ
    circleCellGradingEquiv i rfl

/-- The identification of the first page of the torus model at the cell `i` of `C` with `R` takes
the coefficient of that cell in the corresponding chain of the band. -/
theorem circleMappingTorusFirstPageEquiv_apply (C i : Fin 2) (pq : ℤ × ℤ) (n : ℤ)
    (hn : n = (i : ℤ) + (C : ℤ)) (hpq : pq = (-n - (C : ℤ), (C : ℤ)))
    (x : ((circleMappingTorusSpectralSequence R 1).page 2).X pq) :
    circleMappingTorusFirstPageEquiv R C i pq n hn hpq x =
      ![(((circleMappingTorusFirstPageXIsoX R pq n (by rw [hpq]; ring)).hom.hom x).val C).1,
        (((circleMappingTorusFirstPageXIsoX R pq n (by rw [hpq]; ring)).hom.hom x).val C).2] i := by
  subst hpq
  -- `LinearEquiv.trans_apply` holds by definition, and the chains of the band are the terms of its
  -- complex only after unfolding `chainComplexOn`, which `rw` does not see through.
  exact (circleCellGradingEquiv_apply i rfl _).trans (congrArg (fun y : R × R ↦ ![y.1, y.2] i)
    ((circleMappingTorus R 1).restrictTotalDegreeEquiv_apply_coe _ _
      (circleMappingTorus_mem_band_iff_eq C) (j := i) (by simp [hn])
      ((circleMappingTorusFirstPageXIsoX R _ n (by ring)).hom.hom x)))

/-- The class on the first page of the torus model at the cell `i` of `C` corresponding to `a : R`
is that of the chain of the band with coefficient `a` on that cell. -/
theorem circleMappingTorusFirstPageEquiv_symm_apply (C i : Fin 2) (pq : ℤ × ℤ) (n : ℤ)
    (hn : n = (i : ℤ) + (C : ℤ)) (hpq : pq = (-n - (C : ℤ), (C : ℤ))) (a : R) :
    (circleMappingTorusFirstPageEquiv R C i pq n hn hpq).symm a =
      (circleMappingTorusFirstPageXIsoX R pq n (by rw [hpq]; ring)).inv.hom
        (((circleMappingTorus R 1).restrictTotalDegreeEquiv _ _ (C := C)
          (by subst hpq; exact circleMappingTorus_mem_band_iff_eq C) (j := i)
          (by simp [hn])).symm ((circleCellGradingEquiv i rfl).symm a)) :=
  (rfl)

variable (R) in
/-- **`E^∞` of the torus model at a cell.** On every page `r ≥ 2` the object at the position
`pq = (-n - C, C)` of the cell `i` of the circle `C` is `R`, by the coefficient of that cell on the
first page: these are `E^∞_(0,0) = E^∞_(0,1) = E^∞_(1,0) = E^∞_(1,1) = R`. -/
noncomputable def circleMappingTorusPageEquiv (C i : Fin 2) (pq : ℤ × ℤ) (n : ℤ)
    (hn : n = (i : ℤ) + (C : ℤ)) (hpq : pq = (-n - (C : ℤ), (C : ℤ))) (r : ℤ) (hr : 2 ≤ r) :
    ((circleMappingTorusSpectralSequence R 1).page r).X pq ≃ₗ[R] R :=
  (circleMappingTorusPageXIso R 1 r hr pq).toLinearEquiv ≪≫ₗ
    circleMappingTorusFirstPageEquiv R C i pq n hn hpq

/-- The identification of the torus model at a cell with `R` on the page `r ≥ 2` is that of the
first page. -/
@[simp]
theorem circleMappingTorusPageEquiv_apply (C i : Fin 2) (pq : ℤ × ℤ) (n : ℤ)
    (hn : n = (i : ℤ) + (C : ℤ)) (hpq : pq = (-n - (C : ℤ), (C : ℤ))) (r : ℤ) (hr : 2 ≤ r)
    (x : ((circleMappingTorusSpectralSequence R 1).page r).X pq) :
    circleMappingTorusPageEquiv R C i pq n hn hpq r hr x =
      circleMappingTorusFirstPageEquiv R C i pq n hn hpq
        ((circleMappingTorusPageXIso R 1 r hr pq).hom.hom x) :=
  (rfl)

@[simp]
theorem circleMappingTorusPageEquiv_symm_apply (C i : Fin 2) (pq : ℤ × ℤ) (n : ℤ)
    (hn : n = (i : ℤ) + (C : ℤ)) (hpq : pq = (-n - (C : ℤ), (C : ℤ))) (r : ℤ) (hr : 2 ≤ r)
    (a : R) :
    (circleMappingTorusPageEquiv R C i pq n hn hpq r hr).symm a =
      (circleMappingTorusPageXIso R 1 r hr pq).inv.hom
        ((circleMappingTorusFirstPageEquiv R C i pq n hn hpq).symm a) :=
  (rfl)

/-! ### The abutment -/

variable (R) in
/-- **The graded pieces of the critical-value filtration of the homology of the model.** The
object at `(p, q)` is the graded piece `F_(q+1) / F_q` of the filtration of the abutment in degree
`p + q`, which is the homology of the Bott complex in total degree `-(p + q)`
(`TauCeti.BottChainData.filtrationAbutmentIso`). -/
noncomputable abbrev circleMappingTorusGraded (pq : ℤ × ℤ) : ModuleCat R :=
  cokernel ((CochainComplex.spectralObject (CochainComplex.filtrationFunctor _
    ((circleMappingTorus R u).monotone_filtration (fun C ↦ (((C : ℕ) : ℤ) : ℝ))
      (fun C D _ ↦ circleMappingTorus_pushforward u C D) (circleMappingTorus_boundary_mem u)
      (circleMappingTorus_pushforward_mem u) (monotone_intCast_sub 1)))).abutmentFiltrationMap
        pq.2 (pq.1 + pq.2))

variable (R) in
/-- **Convergence for the model.** On every page `r ≥ 2` with `q ≤ r - 2` and `3 - r ≤ q`, the
object at `(p, q)` is the graded piece of the critical-value filtration of the homology at
`(p, q)`: the cut values `q - 1` lie below both levels for `q = 0` and above both for `q = 2`. -/
noncomputable def circleMappingTorusPageXIsoGraded (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ)
    (hr₀ : pq.2 ≤ r - 2) (hr₁ : 3 - r ≤ pq.2) :
    ((circleMappingTorusSpectralSequence R u).page r).X pq ≅ circleMappingTorusGraded R u pq :=
  (circleMappingTorus R u).spectralSequencePageXIsoGraded _
    (fun C D _ ↦ circleMappingTorus_pushforward u C D) (circleMappingTorus_boundary_mem u)
    (circleMappingTorus_pushforward_mem u) (monotone_intCast_sub 1) (q₀ := 0) (q₁ := 2)
    (fun C ↦ by fin_cases C <;> norm_num) (fun C ↦ by fin_cases C <;> norm_num) r hr pq
    (by lia) (by lia)

/-- **The graded pieces of the homology of the model vanish off the positions of the four
cells**, for every monodromy `u`. -/
theorem isZero_circleMappingTorusGraded (pq : ℤ × ℤ) (h₀ : pq ≠ (0, 0)) (h₁ : pq ≠ (-1, 0))
    (h₂ : pq ≠ (-2, 1)) (h₃ : pq ≠ (-3, 1)) : IsZero (circleMappingTorusGraded R u pq) :=
  (isZero_circleMappingTorusSpectralSequence_page_X u (|pq.2| + 3)
    (by have := abs_nonneg pq.2; lia) pq h₀ h₁ h₂ h₃).of_iso
    (circleMappingTorusPageXIsoGraded R u (|pq.2| + 3) (by have := abs_nonneg pq.2; lia) pq
      (by have := le_abs_self pq.2; lia) (by have := neg_abs_le pq.2; lia)).symm

variable (R) in
/-- **The graded pieces of the homology of the torus model at the cells.** At the position
`pq = (-n - C, C)` of the cell `i` of the circle `C`, the graded piece `F_(C+1) H_n / F_C H_n` of
the critical-value filtration of the homology in total degree `n = i + λ_C` is `R`, by the
coefficient of that cell. So `H₀ = R` is the point class of `C₀`, `H₁` is an extension of `R`, the
class of the vertex of `C₁`, by `F₁ H₁ = R`, the class of `C₀`, and `H₂ = R` is the class of the
edge of `C₁`. -/
noncomputable def circleMappingTorusGradedEquiv (C i : Fin 2) (pq : ℤ × ℤ) (n : ℤ)
    (hn : n = (i : ℤ) + (C : ℤ)) (hpq : pq = (-n - (C : ℤ), (C : ℤ))) :
    circleMappingTorusGraded R 1 pq ≃ₗ[R] R :=
  (circleMappingTorusPageXIsoGraded R 1 3 (by norm_num) pq (by subst hpq; fin_cases C <;> simp)
      (by subst hpq; fin_cases C <;> simp)).symm.toLinearEquiv ≪≫ₗ
    circleMappingTorusPageEquiv R C i pq n hn hpq 3 (by norm_num)

/-- The identification of a graded piece of the homology of the torus model at a cell with `R` is
that of the third page (numbered `3`) of the spectral sequence. -/
@[simp]
theorem circleMappingTorusGradedEquiv_apply (C i : Fin 2) (pq : ℤ × ℤ) (n : ℤ)
    (hn : n = (i : ℤ) + (C : ℤ)) (hpq : pq = (-n - (C : ℤ), (C : ℤ)))
    (x : circleMappingTorusGraded R 1 pq) :
    circleMappingTorusGradedEquiv R C i pq n hn hpq x =
      circleMappingTorusPageEquiv R C i pq n hn hpq 3 (by norm_num)
        ((circleMappingTorusPageXIsoGraded R 1 3 (by norm_num) pq
          (by subst hpq; fin_cases C <;> simp) (by subst hpq; fin_cases C <;> simp)).inv.hom x) :=
  (rfl)

@[simp]
theorem circleMappingTorusGradedEquiv_symm_apply (C i : Fin 2) (pq : ℤ × ℤ) (n : ℤ)
    (hn : n = (i : ℤ) + (C : ℤ)) (hpq : pq = (-n - (C : ℤ), (C : ℤ))) (a : R) :
    (circleMappingTorusGradedEquiv R C i pq n hn hpq).symm a =
      (circleMappingTorusPageXIsoGraded R 1 3 (by norm_num) pq
          (by subst hpq; fin_cases C <;> simp) (by subst hpq; fin_cases C <;> simp)).hom.hom
        ((circleMappingTorusPageEquiv R C i pq n hn hpq 3 (by norm_num)).symm a) :=
  (rfl)

end BottChainData

end TauCeti
