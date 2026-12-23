/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.EtaleNormalForm
public import TauCeti.LinearAlgebra.QuadraticForm.FlatLocallySplit
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.LinearAlgebra.BilinearForm.LocalRing
import TauCeti.LinearAlgebra.QuadraticForm.DiscrNondegenerate
import TauCeti.LinearAlgebra.QuadraticForm.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.RepresentationTheory.Spin.Polarization.Split.Nondegenerate
import TauCeti.RingTheory.AdjoinRoot.FaithfullyFlat
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Nondegenerate quadratic forms are split fppf-locally, in every rank

Let `R` be a commutative ring and `q` a quadratic form on `R^{2n+1}` which is nondegenerate, in the
sense that its half-discriminant is a unit (`QuadraticForm.IsDiscrNondegenerate`). Over a faithfully
flat étale `R`-algebra, `q` becomes isometric to `Σ_{i < n} x_i x_{2n-1-i} + a z²` for a unit `a`.
Over a further free algebra of rank two `a` has a square root, and `q` becomes isometric to the
standard split form `q_{2n+1}` (`TauCeti.QuadraticForm.splitForm`). Nothing is assumed about `2`.
The square root of `a` is the reason for the fppf topology: when `2` is not invertible, the algebra
which contains it need not be étale.

Together with the case of even rank (`TauCeti.LinearAlgebra.QuadraticForm.EtaleNormalForm`), this
shows that the quadratic forms on `Rˡ` which are split over some faithfully flat algebra are exactly
the nondegenerate ones, for every `l`.

The proof has three steps.

* Over a field, a nondegenerate form of rank `2n + 1` has an orthogonal frame: vectors
  `v₁, …, v_{2n}` whose polar values have nonzero determinant, and a vector `w` orthogonal to them
  with `q(w) ≠ 0`. If `2 ≠ 0`, take for `w` any vector with `q(w) ≠ 0` and for `v` a basis of its
  orthogonal complement. In characteristic two, take for `w` a nonzero vector in the kernel of the
  polar form, which is alternating on a space of odd dimension, and for `v` a basis of a complement
  of its line.
* A frame over `R ⧸ m`, for `m` maximal, lifts to vectors over `R` for which the orthogonality
  relations hold exactly. They form a frame over a principal localization `R[1/s]` with `s ∉ m`.
  Finitely many of these cover the spectrum, and their product is a faithfully flat étale algebra.
* Over an algebra with an orthogonal frame, the form restricted to the span of the `v i` is
  nondegenerate of even rank, so it is split étale locally.

## Main results

* `QuadraticForm.IsDiscrNondegenerate.exists_faithfullyFlat_etale_equivalent_prod_smul_sq`: a
  nondegenerate form of rank `2n + 1` is étale locally `q_{2n} ⊥ a z²` with `a` a unit.
* `QuadraticForm.IsDiscrNondegenerate.exists_faithfullyFlat_equivalent_splitForm`: a nondegenerate
  form of any rank is split over a faithfully flat algebra of finite presentation.
* `QuadraticForm.isFlatLocallySplit_iff_isDiscrNondegenerate`: a form of any rank is split over
  some faithfully flat algebra exactly when it is nondegenerate. So the Dickson invariant
  `TauCeti.QuadraticOrthogonal.dicksonMap` and the group scheme
  `TauCeti.QuadraticOrthogonal.dicksonKernelGroupScheme` of `SO(q)` are defined for every
  nondegenerate form of rank `2n ≥ 2`.
* `QuadraticForm.isFlatLocallySplit_iff_isUnit_discrim`: the case of binary forms.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, Lemma C.2.1 (p. 309).
-/

public section

open Matrix Module QuadraticMap TauCeti
open TauCeti.QuadraticForm (splitForm splitFormTwoMulAddOneIsometryEquiv)

namespace QuadraticForm

universe u

/-- An **orthogonal frame** for a form `Q` on a module of rank `2n + 1`: vectors `v₁, …, v_{2n}` and
`w` orthogonal to all of them. -/
private structure IsOrthogonalFrame {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {n : ℕ} (Q : QuadraticForm A M) (v : Fin (2 * n) → M) (w : M) : Prop where
  polar_eq_zero : ∀ i, polar Q (v i) w = 0
  isUnit_det : IsUnit (of fun i j ↦ polar Q (v i) (v j)).det
  isUnit_apply : IsUnit (Q w)

section Field

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M] {q : QuadraticForm k M} {n : ℕ}

/-- In characteristic two, the polar form of a form of odd rank has a nonzero vector `w` in its
kernel. A complement of the line of `w` and `w` itself form an orthogonal frame. -/
private theorem exists_isOrthogonalFrame_of_two_eq_zero (h2 : (2 : k) = 0)
    (hq : q.IsDiscrNondegenerate) (hn : finrank k M = 2 * n + 1) :
    ∃ (v : Fin (2 * n) → M) (w : M), IsOrthogonalFrame q v w := by
  have := hq.finite
  let b : Basis (Fin (2 * n + 1)) k M := finBasisOfFinrankEq k M hn
  have hdet : (LinearMap.BilinForm.toMatrix b q.polarBilin).det = 0 := by
    rw [← polarDiscr_def, ← two_mul_halfDiscr (by simp), h2, zero_mul]
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ LinearMap.ker q.polarBilin, w ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun hker ↦ ?_
    exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp
      (LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr hker) hdet
  have hpol (x : M) : polar q x w = 0 := by
    rw [polar_comm]
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hw) x
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (k ∙ w)
  have hrank : finrank k W = 2 * n := by
    have h := Submodule.finrank_add_eq_of_isCompl hW
    rw [finrank_span_singleton hw0, hn] at h
    omega
  let t : Basis (Fin (2 * n)) k W := finBasisOfFinrankEq k W hrank
  have horth : ∀ x ∈ W, ∀ y ∈ k ∙ w, polar q x y = 0 := fun x _ y hy ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [polar_smul_right, hpol, smul_zero]
  let line : (q w • (QuadraticMap.sq : QuadraticForm k k)).IsometryEquiv (q.restrict (k ∙ w)) :=
    { toLinearEquiv := LinearEquiv.toSpanNonzeroSingleton k M w hw0
      map_app' := fun c ↦ by
        rw [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap, restrict_apply,
          LinearEquiv.toSpanNonzeroSingleton_apply, QuadraticMap.map_smul]
        simp [mul_comm] }
  have hequiv : ((q.restrict W).prod (q w • QuadraticMap.sq)).Equivalent q :=
    ⟨((IsometryEquiv.refl _).prod line).trans
      (IsometryEquiv.prodRestrictOfIsCompl q hW.symm horth)⟩
  obtain ⟨hW, hw⟩ := (isDiscrNondegenerate_prod_iff (by simp) t (Basis.singleton Unit k)).mp
    (hq.of_equivalent hequiv.symm)
  rw [isDiscrNondegenerate_iff_of_even t (by simp), polarDiscr_def, polarBilin_restrict] at hW
  refine ⟨fun i ↦ t i, w, fun i ↦ hpol _, ?_, isDiscrNondegenerate_smul_sq_iff.mp hw⟩
  convert hW using 2
  ext i j
  rw [of_apply, LinearMap.BilinForm.toMatrix_apply, LinearMap.domRestrict₁₂_apply,
    polarBilin_apply_apply]

/-- A nondegenerate form of odd rank over a field has an orthogonal frame. -/
private theorem exists_isOrthogonalFrame_of_field (hq : q.IsDiscrNondegenerate)
    (hn : finrank k M = 2 * n + 1) :
    ∃ (v : Fin (2 * n) → M) (w : M), IsOrthogonalFrame q v w := by
  by_cases h2 : (2 : k) = 0
  · exact exists_isOrthogonalFrame_of_two_eq_zero h2 hq hn
  have := hq.finite
  let b : Basis (Fin (2 * n + 1)) k M := finBasisOfFinrankEq k M hn
  -- some value of `q` is nonzero, since the values generate the unit ideal
  obtain ⟨w, hw⟩ : ∃ w, q w ≠ 0 := by
    by_contra! h
    have h1 := span_range_eq_top_of_isDiscrNondegenerate b hq
    rw [show Set.range q = {0} from Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨0, map_zero q⟩, by rintro _ ⟨x, rfl⟩; exact h x⟩, Ideal.span_singleton_zero] at h1
    exact bot_ne_top h1
  have hdet : IsUnit (LinearMap.BilinForm.toMatrix b q.polarBilin).det := by
    rw [← polarDiscr_def, ← two_mul_halfDiscr (by simp)]
    exact (isUnit_iff_ne_zero.mpr h2).mul ((isDiscrNondegenerate_iff_of_odd b (by simp)).mp hq)
  have hww : IsUnit (q.polarBilin w w) := by
    rw [polarBilin_apply_apply, polar_self]
    exact isUnit_iff_ne_zero.mpr (by simpa using ⟨h2, hw⟩)
  obtain ⟨t, ht⟩ :=
    (isSymm_polarBilin q).exists_basis_orthogonal_span_singleton_isUnit_det b hdet hww
  refine ⟨fun i ↦ t i, w, fun i ↦ ?_, ?_, isUnit_iff_ne_zero.mpr hw⟩
  · rw [polar_comm]
    exact (t i).property w (Submodule.mem_span_singleton_self w)
  · convert ht using 2
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply]

end Field

variable {R : Type u} [CommRing R] {n : ℕ} {q : QuadraticForm R (Fin (2 * n + 1) → R)}

/-- If a ring map `φ` carries the polar form of `Q` to that of `Q'`, it carries Gram determinants of
the first to Gram determinants of the second. -/
private theorem det_polar_comp {A B F ι κ : Type*} [CommRing A] [CommRing B] [FunLike F A B]
    [RingHomClass F A B] [Fintype κ] [DecidableEq κ] {Q : QuadraticForm A (ι → A)}
    {Q' : QuadraticForm B (ι → B)} (φ : F)
    (h : ∀ x y, polar Q' (φ ∘ x) (φ ∘ y) = φ (polar Q x y)) (v : κ → ι → A) :
    (of fun i j ↦ polar Q' (φ ∘ v i) (φ ∘ v j)).det = φ (of fun i j ↦ polar Q (v i) (v j)).det := by
  rw [← RingHom.coe_coe φ, RingHom.map_det]
  congr 1
  ext i j
  rw [of_apply, RingHom.coe_coe, h, RingHom.mapMatrix_apply, Matrix.map_apply, of_apply,
    RingHom.coe_coe]

/-- The image of an orthogonal frame under a map of `R`-algebras is an orthogonal frame. -/
private theorem IsOrthogonalFrame.map {A B : Type*} [CommRing A] [Algebra R A] [CommRing B]
    [Algebra R B] {v : Fin (2 * n) → Fin (2 * n + 1) → A} {w : Fin (2 * n + 1) → A}
    (h : IsOrthogonalFrame (baseChangeForm q A) v w) (φ : A →ₐ[R] B) :
    IsOrthogonalFrame (baseChangeForm q B) (fun i ↦ φ ∘ v i) (φ ∘ w) where
  polar_eq_zero i := by rw [polar_baseChangeForm_algHom_comp, h.polar_eq_zero, map_zero]
  isUnit_det := by
    rw [det_polar_comp φ (polar_baseChangeForm_algHom_comp q φ)]
    exact h.isUnit_det.map φ
  isUnit_apply := by
    rw [baseChangeForm_algHom_comp]
    exact h.isUnit_apply.map φ

/-- A family over a product of algebras is an orthogonal frame if its components are. -/
private theorem IsOrthogonalFrame.pi {κ : Type*} {A : κ → Type*} [∀ s, CommRing (A s)]
    [∀ s, Algebra R (A s)] {v : Fin (2 * n) → Fin (2 * n + 1) → ∀ s, A s}
    {w : Fin (2 * n + 1) → ∀ s, A s}
    (h : ∀ s, IsOrthogonalFrame (baseChangeForm q (A s)) (fun i ↦ Pi.evalAlgHom R A s ∘ v i)
      (Pi.evalAlgHom R A s ∘ w)) :
    IsOrthogonalFrame (baseChangeForm q (∀ s, A s)) v w where
  polar_eq_zero i := funext fun s ↦ by
    have := (h s).polar_eq_zero i
    rwa [polar_baseChangeForm_algHom_comp] at this
  isUnit_det := Pi.isUnit_iff.mpr fun s ↦ by
    have := (h s).isUnit_det
    rwa [det_polar_comp _ (polar_baseChangeForm_algHom_comp q (Pi.evalAlgHom R A s))] at this
  isUnit_apply := Pi.isUnit_iff.mpr fun s ↦ by
    have := (h s).isUnit_apply
    rwa [baseChangeForm_algHom_comp] at this

/-- Vectors over `R` with `w` orthogonal to every `v i` are an orthogonal frame over every algebra
in which `det (v i, v j) q(w)` is invertible. -/
private theorem isOrthogonalFrame_algebraMap_comp {v : Fin (2 * n) → Fin (2 * n + 1) → R}
    {w : Fin (2 * n + 1) → R} (h : ∀ i, polar q (v i) w = 0) (A : Type*) [CommRing A] [Algebra R A]
    (hA : IsUnit (algebraMap R A ((of fun i j ↦ polar q (v i) (v j)).det * q w))) :
    IsOrthogonalFrame (baseChangeForm q A) (fun i ↦ algebraMap R A ∘ v i) (algebraMap R A ∘ w) := by
  rw [map_mul, IsUnit.mul_iff] at hA
  refine ⟨fun i ↦ by rw [polar_baseChangeForm_algebraMap_comp, h, map_zero], ?_, ?_⟩
  · rw [det_polar_comp _ (polar_baseChangeForm_algebraMap_comp q A)]
    exact hA.1
  · rw [baseChangeForm_algebraMap_comp]
    exact hA.2

/-- For a nondegenerate form of odd rank and a maximal ideal `m`, there are vectors over `R` which
form an orthogonal frame wherever an element `s ∉ m` is invertible: the vectors `v i` lift a frame
over `R ⧸ m`, and `w` is `d` times the projection of a lift to the orthogonal complement of the
`v i`, for `d` their Gram determinant. -/
private theorem exists_vectors_notMem (hq : q.IsDiscrNondegenerate) (m : Ideal R) [m.IsMaximal] :
    ∃ (v : Fin (2 * n) → Fin (2 * n + 1) → R) (w : Fin (2 * n + 1) → R),
      (∀ i, polar q (v i) w = 0) ∧ (of fun i j ↦ polar q (v i) (v j)).det * q w ∉ m := by
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  obtain ⟨v₀, w₀, h⟩ := exists_isOrthogonalFrame_of_field (n := n)
    (hq.baseChangeForm (R ⧸ m)) (by simp)
  have hsurj : Function.Surjective (algebraMap R (R ⧸ m)) := by
    rw [Ideal.Quotient.algebraMap_eq]
    exact Ideal.Quotient.mk_surjective
  choose v hv using fun i j ↦ hsurj (v₀ i j)
  choose w hw using fun j ↦ hsurj (w₀ j)
  have hv' (i) : algebraMap R (R ⧸ m) ∘ v i = v₀ i := funext (hv i)
  have hw' : algebraMap R (R ⧸ m) ∘ w = w₀ := funext hw
  let G : Matrix (Fin (2 * n)) (Fin (2 * n)) R := of fun i j ↦ polar q (v i) (v j)
  let c : Fin (2 * n) → R := fun i ↦ polar q (v i) w
  let w' : Fin (2 * n + 1) → R := G.det • w - ∑ j, (G.adjugate *ᵥ c) j • v j
  have hG : algebraMap R (R ⧸ m) G.det = (of fun i j ↦ polar (baseChangeForm q (R ⧸ m)) (v₀ i)
      (v₀ j)).det := by
    simp only [← hv']
    exact (det_polar_comp _ (polar_baseChangeForm_algebraMap_comp q _) v).symm
  have hc (i) : algebraMap R (R ⧸ m) (c i) = 0 := by
    rw [← polar_baseChangeForm_algebraMap_comp, hv', hw', h.polar_eq_zero]
  have hw'₀ : algebraMap R (R ⧸ m) ∘ w' = algebraMap R (R ⧸ m) G.det • w₀ := by
    rw [← hw']
    have hc' (i) : Ideal.Quotient.mk m (c i) = 0 := by
      rw [← Ideal.Quotient.algebraMap_eq, hc]
    ext j
    simp [w', mulVec, dotProduct, hc']
  refine ⟨v, w', fun i ↦ ?_, fun hmem ↦ ?_⟩
  · have hsum : polar q (v i) (∑ j, (G.adjugate *ᵥ c) j • v j) = G.det * c i := by
      rw [← polarBilin_apply_apply, map_sum]
      have hcramer := congrFun (mulVec_cramer G c) i
      rw [cramer_eq_adjugate_mulVec, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] at hcramer
      rw [← hcramer]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, polarBilin_apply_apply, smul_eq_mul, mul_comm]
      simp only [G, of_apply]
    rw [polar_sub_right, hsum, polar_smul_right, smul_eq_mul, sub_self]
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.algebraMap_eq, map_mul,
      ← baseChangeForm_algebraMap_comp, hw'₀, QuadraticMap.map_smul, hG] at hmem
    exact (h.isUnit_det.mul ((h.isUnit_det.mul h.isUnit_det).mul h.isUnit_apply)).ne_zero hmem

/-- A nondegenerate form of odd rank has an orthogonal frame over a faithfully flat étale
algebra. -/
private theorem exists_faithfullyFlat_etale_isOrthogonalFrame (hq : q.IsDiscrNondegenerate) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Module.FaithfullyFlat R S)
      (_ : Algebra.Etale R S) (v : Fin (2 * n) → Fin (2 * n + 1) → S) (w : Fin (2 * n + 1) → S),
        IsOrthogonalFrame (baseChangeForm q S) v w := by
  have hP : Ideal.span {s : R | ∃ (v : Fin (2 * n) → Fin (2 * n + 1) → R)
      (w : Fin (2 * n + 1) → R), (∀ i, polar q (v i) w = 0) ∧
        (of fun i j ↦ polar q (v i) (v j)).det * q w = s} = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨v, w, h, hs⟩ := exists_vectors_notMem hq m
    exact hs (hle (Ideal.subset_span ⟨v, w, h, rfl⟩))
  obtain ⟨t, htP, ht⟩ := (Ideal.span_eq_top_iff_finite _).mp hP
  choose v w h hs using fun s : t ↦ htP s.property
  let S := ∀ s : t, Localization.Away (s : R)
  have : Module.FaithfullyFlat R S := by
    rw [← RingHom.faithfullyFlat_algebraMap_iff]
    exact RingHom.FaithfullyFlat.pi_algebraMap_localizationAway _ (by simpa using ht)
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance,
    fun i j s ↦ algebraMap R _ (v s i j), fun j s ↦ algebraMap R _ (w s j), .pi fun s ↦ ?_⟩
  refine isOrthogonalFrame_algebraMap_comp (h s) (Localization.Away (s : R)) ?_
  rw [hs s]
  exact IsLocalization.Away.algebraMap_isUnit (s : R)

/-- A linear map carrying `q_{2n} ⊥ a z²`, for a unit `a`, to a form `Q` of rank `2n + 1` is an
isometry, since the source is nondegenerate. -/
private theorem equivalent_prod_smul_sq_of_comp_eq {T : Type*} [CommRing T]
    {Q : QuadraticForm T (Fin (2 * n + 1) → T)} {a : T} (ha : IsUnit a)
    {f : ((Fin (2 * n) → T) × T) →ₗ[T] (Fin (2 * n + 1) → T)}
    (hf : Q.comp f = (splitForm T (2 * n)).prod (a • (QuadraticMap.sq : QuadraticForm T T))) :
    Q.Equivalent ((splitForm T (2 * n)).prod (a • (QuadraticMap.sq : QuadraticForm T T))) := by
  have hbij : Function.Bijective f := by
    let b := (Pi.basisFun T (Fin (2 * n))).prod (Basis.singleton Unit T)
    refine bijective_of_isUnit_normalizedDiscr_comp Q
      (b.reindex (Fintype.equivFinOfCardEq (by simp))) (Pi.basisFun T _) f ?_
    rw [hf, ← isDiscrNondegenerate_iff,
      isDiscrNondegenerate_prod_iff (by simp) (Pi.basisFun T _) (Basis.singleton Unit T)]
    exact ⟨isDiscrNondegenerate_splitForm T (2 * n), isDiscrNondegenerate_smul_sq_iff.mpr ha⟩
  exact ⟨QuadraticMap.IsometryEquiv.symm
    { toLinearEquiv := LinearEquiv.ofBijective f hbij
      map_app' := fun x ↦ by
        rw [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap, LinearEquiv.ofBijective_apply,
          ← hf, QuadraticMap.comp_apply] }⟩

/-- **A form with an orthogonal frame is étale locally `q_{2n} ⊥ a x²`**, for `a = Q(w)`. The form
is nondegenerate of even rank on the span of the vectors `v i`, so it is split there after an étale
extension. -/
private theorem IsOrthogonalFrame.exists_faithfullyFlat_etale {S : Type u} [CommRing S]
    {Q : QuadraticForm S (Fin (2 * n + 1) → S)} {v : Fin (2 * n) → Fin (2 * n + 1) → S}
    {w : Fin (2 * n + 1) → S} (h : IsOrthogonalFrame Q v w) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra S T) (_ : Module.FaithfullyFlat S T)
      (_ : Algebra.Etale S T), (Q.baseChangeForm T).Equivalent ((splitForm T (2 * n)).prod
        (algebraMap S T (Q w) • (QuadraticMap.sq : QuadraticForm T T))) := by
  let V : Matrix (Fin (2 * n + 1)) (Fin (2 * n)) S := (of v)ᵀ
  let q₀ : QuadraticForm S (Fin (2 * n) → S) := Q.comp V.mulVecLin
  have hV (i) : V *ᵥ Pi.single i 1 = v i := by
    ext j
    simp [V]
  have hq₀ : q₀.IsDiscrNondegenerate := by
    rw [isDiscrNondegenerate_iff_of_even (Pi.basisFun S _) (by simp), polarDiscr_def]
    convert h.isUnit_det using 2
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, polarBilin_apply_apply, Pi.basisFun_apply,
      Pi.basisFun_apply, of_apply, ← hV i, ← hV j]
    simp only [q₀, polar, QuadraticMap.comp_apply, mulVecLin_apply, mulVec_add]
  obtain ⟨T, _, _, _, _, ⟨e⟩⟩ := hq₀.exists_faithfullyFlat_etale_equivalent_splitForm
  refine ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  set a := algebraMap S T (Q w)
  let V' : Matrix (Fin (2 * n + 1)) (Fin (2 * n)) T := V.map (algebraMap S T)
  have hV' (x) : Q.baseChangeForm T (V' *ᵥ x) = q₀.baseChangeForm T x :=
    baseChangeForm_map_mulVec (fun x ↦ by rw [QuadraticMap.comp_apply, mulVecLin_apply]) T x
  have hcol (j) : V'ᵀ j = algebraMap S T ∘ v j := by
    ext i
    simp [V', V]
  have horth (x) : polar (Q.baseChangeForm T) (V' *ᵥ x) (algebraMap S T ∘ w) = 0 := by
    rw [mulVec_eq_sum, ← polarBilin_apply_apply, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [op_smul_eq_smul, map_smul, LinearMap.smul_apply, polarBilin_apply_apply, hcol,
      polar_baseChangeForm_algebraMap_comp, h.polar_eq_zero, map_zero, smul_zero]
  let f : ((Fin (2 * n) → T) × T) →ₗ[T] (Fin (2 * n + 1) → T) :=
    (V'.mulVecLin ∘ₗ (e.symm.toLinearEquiv : (Fin (2 * n) → T) →ₗ[T] _)).coprod
      (LinearMap.toSpanSingleton T _ (algebraMap S T ∘ w))
  have hf : (Q.baseChangeForm T).comp f =
      (splitForm T (2 * n)).prod (a • (QuadraticMap.sq : QuadraticForm T T)) := by
    ext ⟨x, c⟩
    have hfx : f (x, c) = V' *ᵥ e.symm x + c • (algebraMap S T ∘ w) := by
      simp only [f, LinearMap.coprod_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        IsometryEquiv.coe_toLinearEquiv, mulVecLin_apply, LinearMap.toSpanSingleton_apply]
    rw [QuadraticMap.comp_apply, hfx, QuadraticMap.map_add (Q.baseChangeForm T),
      polar_smul_right, horth, smul_zero, add_zero, hV', e.symm.map_app,
      QuadraticMap.map_smul, baseChangeForm_algebraMap_comp]
    simp [a, Algebra.smul_def, mul_comm]
  exact equivalent_prod_smul_sq_of_comp_eq (h.isUnit_apply.map _) hf

/-- **Nondegenerate quadratic forms of odd rank are étale locally `q_{2n} ⊥ a x²`.** If `q` is a
nondegenerate quadratic form on `R^{2n+1}`, that is, its half-discriminant is a unit, there are a
faithfully flat étale `R`-algebra `T` and a unit `a` of `T` such that `q` becomes isometric over
`T` to `Σ_{i < n} x_i x_{2n-1-i} + a z²`. Nothing is assumed about `2`. -/
theorem IsDiscrNondegenerate.exists_faithfullyFlat_etale_equivalent_prod_smul_sq
    (hq : q.IsDiscrNondegenerate) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T) (_ : Module.FaithfullyFlat R T)
      (_ : Algebra.Etale R T) (a : Tˣ),
        (q.baseChangeForm T).Equivalent ((splitForm T (2 * n)).prod
          ((a : T) • (QuadraticMap.sq : QuadraticForm T T))) := by
  obtain ⟨S, _, _, _, _, v, w, h⟩ := exists_faithfullyFlat_etale_isOrthogonalFrame hq
  obtain ⟨T, _, _, _, _, hT⟩ := h.exists_faithfullyFlat_etale
  let _ : Algebra R T := ((algebraMap S T).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S T := .of_algebraMap_eq fun _ ↦ rfl
  rw [baseChangeForm_baseChangeForm] at hT
  exact ⟨T, inferInstance, inferInstance, .trans R S T, .comp R S T,
    (h.isUnit_apply.map (algebraMap S T)).unit, hT⟩

/-- **Nondegenerate quadratic forms of odd rank are split fppf-locally.** If `q` is a nondegenerate
quadratic form on `R^{2n+1}`, there is a faithfully flat `R`-algebra `T` of finite presentation over
which `q` is isometric to the standard split form `q_{2n+1}`. -/
private theorem IsDiscrNondegenerate.exists_faithfullyFlat_equivalent_splitForm_odd
    (hq : q.IsDiscrNondegenerate) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T) (_ : Module.FaithfullyFlat R T)
      (_ : Algebra.FinitePresentation R T),
        (q.baseChangeForm T).Equivalent (splitForm T (2 * n + 1)) := by
  obtain ⟨S₀, _, _, _, _, v₀, w₀, h₀⟩ := exists_faithfullyFlat_etale_isOrthogonalFrame hq
  -- rescale `w` by a square root of its value
  obtain ⟨S, _, _, _, _, s, hs, hsq⟩ :=
    exists_faithfullyFlat_finitePresentation_isUnit_pow_eq h₀.isUnit_apply two_ne_zero
  let _ : Algebra R S := ((algebraMap S₀ S).comp (algebraMap R S₀)).toAlgebra
  have : IsScalarTower R S₀ S := .of_algebraMap_eq fun _ ↦ rfl
  have h₁ := h₀.map (IsScalarTower.toAlgHom R S₀ S)
  set v := fun i ↦ IsScalarTower.toAlgHom R S₀ S ∘ v₀ i
  set w := IsScalarTower.toAlgHom R S₀ S ∘ w₀
  obtain ⟨c, hc⟩ := hs.exists_right_inv
  have hw : q.baseChangeForm S (c • w) = 1 := by
    rw [QuadraticMap.map_smul, baseChangeForm_algHom_comp, IsScalarTower.coe_toAlgHom', ← hsq,
      smul_eq_mul]
    linear_combination (s * c + 1) * hc
  have h : IsOrthogonalFrame (q.baseChangeForm S) v (c • w) :=
    ⟨fun i ↦ by rw [polar_smul_right, h₁.polar_eq_zero, smul_zero], h₁.isUnit_det,
      hw ▸ isUnit_one⟩
  obtain ⟨T, _, _, _, _, hT⟩ := h.exists_faithfullyFlat_etale
  let _ : Algebra R T := ((algebraMap S T).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S T := .of_algebraMap_eq fun _ ↦ rfl
  have : Module.FaithfullyFlat R S := .trans R S₀ S
  have : Algebra.FinitePresentation R S := .trans R S₀ S
  rw [baseChangeForm_baseChangeForm, hw, map_one, one_smul] at hT
  refine ⟨T, inferInstance, inferInstance, .trans R S T, .trans R S T,
    hT.trans ⟨(splitFormTwoMulAddOneIsometryEquiv T n).symm⟩⟩

/-- **Nondegenerate quadratic forms are split fppf-locally**, in every rank `l`. If `q` is a
nondegenerate quadratic form on `Rˡ`, there is a faithfully flat `R`-algebra `T` of finite
presentation over which `q` is isometric to the standard split form
`q_l(x) = Σ_{2i < l} x_i x_{l-1-i}`. Nothing is assumed about `2`. In even rank `T` can be taken
étale (`QuadraticForm.IsDiscrNondegenerate.exists_faithfullyFlat_etale_equivalent_splitForm`). -/
theorem IsDiscrNondegenerate.exists_faithfullyFlat_equivalent_splitForm {l : ℕ}
    {q : QuadraticForm R (Fin l → R)} (hq : q.IsDiscrNondegenerate) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T) (_ : Module.FaithfullyFlat R T)
      (_ : Algebra.FinitePresentation R T), (q.baseChangeForm T).Equivalent (splitForm T l) := by
  obtain ⟨n, rfl | rfl⟩ := l.even_or_odd'
  · obtain ⟨T, _, _, _, _, h⟩ := hq.exists_faithfullyFlat_etale_equivalent_splitForm
    exact ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, h⟩
  · exact hq.exists_faithfullyFlat_equivalent_splitForm_odd

/-- **A nondegenerate quadratic form is flat-locally split**, in every rank. By
`QuadraticForm.IsDiscrNondegenerate.exists_faithfullyFlat_equivalent_splitForm`, the faithfully flat
algebra which splits it can be taken of finite presentation, and étale in even rank. -/
theorem IsDiscrNondegenerate.isFlatLocallySplit {l : ℕ} {q : QuadraticForm R (Fin l → R)}
    (hq : q.IsDiscrNondegenerate) : IsFlatLocallySplit q := by
  obtain ⟨T, _, _, _, _, h⟩ := hq.exists_faithfullyFlat_equivalent_splitForm
  obtain ⟨P, hP⟩ := exists_isSplitting_iff_equivalent.mpr h
  exact hP.isFlatLocallySplit

/-- **The flat-locally split forms on `Rˡ` are the nondegenerate ones**, in every rank `l`. -/
theorem isFlatLocallySplit_iff_isDiscrNondegenerate {l : ℕ} {q : QuadraticForm R (Fin l → R)} :
    IsFlatLocallySplit q ↔ q.IsDiscrNondegenerate := by
  refine ⟨fun h ↦ ?_, fun hq ↦ hq.isFlatLocallySplit⟩
  obtain ⟨T, _, _, P, _, hP⟩ := isFlatLocallySplit_iff.mp h
  exact .of_baseChangeForm T <| (isDiscrNondegenerate_splitForm T l).of_equivalent
    (exists_isSplitting_iff_equivalent.mp ⟨P, hP⟩).symm

/-- **A binary form is flat-locally split exactly when its discriminant is a unit**: the form
`a x² + b x y + c y²` splits over a faithfully flat algebra if and only if `b² - 4 a c` is a unit.
No coefficient need be a unit. -/
theorem isFlatLocallySplit_iff_isUnit_discrim {q : QuadraticForm R (Fin 2 → R)} :
    IsFlatLocallySplit q ↔ IsUnit (discrim (q (Pi.single 0 1))
      (polar q (Pi.single 0 1) (Pi.single 1 1)) (q (Pi.single 1 1))) := by
  rw [isFlatLocallySplit_iff_isDiscrNondegenerate,
    isDiscrNondegenerate_iff_of_even (Pi.basisFun R (Fin 2)) (by simp), polarDiscr_fin_two,
    IsUnit.neg_iff, Pi.basisFun_apply, Pi.basisFun_apply]

end QuadraticForm
