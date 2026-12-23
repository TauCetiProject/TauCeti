/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Projective.MinimalResolution.Free
public import TauCeti.Algebra.Category.ModuleCat.Projective.MinimalResolution.Syzygy
public import TauCeti.Algebra.Homology.Periodic.Minimal
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Cokernel.PeriodicResolution
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Cokernel.Reduced

/-!
# Eventual periodicity of minimal resolutions over a hypersurface

Let `(S, 𝔪)` be a regular local ring, `w` a non-zero-divisor with `R = S/(w)` local (so that
`w ∈ 𝔪`), and `M` a finitely generated `R`-module. Eisenbud's theorem says that the minimal free
resolution of `M` over `R` becomes periodic of period at most two after at most
`dim R - depth M + 1` steps, and that its periodic part is the reduction modulo `w` of a reduced
matrix factorization of `w`.

* **Reduced factorizations give minimal resolutions.** If both maps of a matrix factorization `X`
  take values in `𝔪` times their targets, so do the maps of its reduction modulo `w`, and the
  two-periodic resolution of the cokernel of the reduction
  (`TauCeti.MatrixFactorization.quotientCokernelProjectiveResolution`) is minimal
  (`TauCeti.MatrixFactorization.IsReduced.isMinimal_quotientCokernelProjectiveResolution_complex`).
* **Maximal Cohen–Macaulay modules without free summands.** Such a module is the cokernel of a
  reduced matrix factorization, so by the uniqueness of minimal resolutions every minimal
  resolution of it is isomorphic to the two-periodic resolution of that factorization
  (`exists_isReduced_nonempty_iso_resolutionComplex_of_forall_not_isUnimodular`, in the namespace
  `TauCeti.MatrixFactorization`).
* **Syzygies.** In a minimal resolution `P` of `M`, the first syzygy `K = ker (P₀ → M)` satisfies
  `depth K ≥ min (depth P₀) (depth M + 1)` by the depth lemma, and `dim R ≤ depth P₀`; so
  `dim R ≤ depth M + p + 1` gives `dim R ≤ depth K + p`. If `M` is maximal Cohen–Macaulay, hence
  Gorenstein-projective, then `K` has no free summand: `K ⊆ 𝔪 P₀`, and a functional on `K` extends
  to `P₀` because `Ext¹(M, R) = 0`. Dropping the first term of `P` gives a minimal resolution of
  `K` (`CategoryTheory.ProjectiveResolution.truncate`), and induction on `p` gives the main
  theorem.

## Main results

* `TauCeti.MatrixFactorization.exists_isReduced_nonempty_truncate_iterate_iso`: **Eisenbud's
  periodicity.** If `dim R ≤ depth M + p`, then after dropping its first `p + 1` terms a minimal
  resolution of `M` by finite modules is the two-periodic resolution of a reduced matrix
  factorization of `w`.
* `CategoryTheory.ProjectiveResolution.hasPeriodicTail_of_ringKrullDim_le_depth_add` and
  `CategoryTheory.ProjectiveResolution.hasPeriodicTail_of_ringKrullDim_le`: such a resolution has a
  periodic tail of period two after `p + 1` terms, in particular after `n + 1` terms when
  `dim R ≤ n`.
* `CategoryTheory.ProjectiveResolution.hasPeriodicTail_zero_of_forall_not_isUnimodular`: the
  minimal resolution of a maximal Cohen–Macaulay module without free summands is two-periodic from
  the start.
* `ModuleCat.hasPeriodicTail_minimalFreeResolution_complex`: the minimal free resolution
  `ModuleCat.minimalFreeResolution M` is periodic of period two after `n + 1` terms when
  `dim R ≤ n`.

## References

* D. Eisenbud, *Homological algebra on a complete intersection, with an application to group
  representations*, Trans. Amer. Math. Soc. **260** (1980), Section 6, Theorem 6.1.
* R.-O. Buchweitz, *Maximal Cohen–Macaulay Modules and Tate Cohomology*, Mathematical Surveys
  and Monographs **262** (2021), Section 4.
-/

public section

open CategoryTheory Limits IsLocalRing

universe u

namespace TauCeti.MatrixFactorization

variable {S : Type u} [CommRing S] {w : S}

/-! ### Reduced factorizations give minimal resolutions -/

section IsLocalRing

variable [IsLocalRing S]

/-- The reduction modulo `w` of a reduced matrix factorization is a minimal two-periodic complex:
both of its differentials take values in the Jacobson radical of `S/(w)` times their targets. -/
theorem IsReduced.isMinimal_quotientPeriodicComplex_obj {X : MatrixFactorization S w}
    (hX : X.IsReduced) : (quotientPeriodicComplex.obj X).IsMinimal := by
  -- The surjection `S ⟶ S/(w)` sends `𝔪`, the Jacobson radical of `S`, into the radical.
  have hle : maximalIdeal S ≤
      (Ring.jacobson (S ⧸ Ideal.span {w})).comap (Ideal.Quotient.mk (Ideal.span {w})) := by
    rw [← ringJacobson_eq_maximalIdeal]
    exact Ring.le_comap_jacobson _
  rw [HomologicalComplex.isMinimal_iff_forall_rel]
  rintro i _ rfl
  fin_cases i
  · exact ModuleCat.ExtendScalars.range_map_le_smul_top hle hX.range_d₀_le
  · exact ModuleCat.ExtendScalars.range_map_le_smul_top hle hX.range_d₁_le

/-- **Eisenbud's periodic resolution of a reduced factorization is minimal.** For a reduced matrix
factorization `X` of a non-zero-divisor `w`, the two-periodic projective resolution of the
cokernel of its reduction modulo `w` is minimal. -/
theorem IsReduced.isMinimal_quotientCokernelProjectiveResolution_complex
    (hw : w ∈ nonZeroDivisors S) {X : MatrixFactorization S w} (hX : X.IsReduced) :
    (quotientCokernelProjectiveResolution hw X).complex.IsMinimal := by
  rw [quotientCokernelProjectiveResolution_complex]
  exact PeriodicComplex.isMinimal_resolutionComplex hX.isMinimal_quotientPeriodicComplex_obj 1

end IsLocalRing

/-! ### Minimal resolutions over a hypersurface in a regular local ring -/

variable [IsRegularLocalRing S] [IsLocalRing (S ⧸ Ideal.span {w})]
  {M : ModuleCat.{u} (S ⧸ Ideal.span {w})} (P : ProjectiveResolution M)
  [∀ i, Module.Finite (S ⧸ Ideal.span {w}) (P.complex.X i)]

/-- **Minimal resolutions of maximal Cohen–Macaulay modules without free summands.** Let `S` be a
regular local ring and `w` a non-zero-divisor with `R = S/(w)` local. If an `R`-module `M` is
maximal Cohen–Macaulay, `dim R ≤ depth M`, and has no unimodular element, that is, no nonzero free
direct summand, then every minimal projective resolution `P` of `M` by finite modules is
isomorphic to the two-periodic resolution `⋯ ⟶ X₀' ⟶ X₁'` of a reduced matrix factorization `X`
of `w`. -/
theorem exists_isReduced_nonempty_iso_resolutionComplex_of_forall_not_isUnimodular
    (hP : P.complex.IsMinimal) (hw : w ∈ nonZeroDivisors S)
    (hM : ringKrullDim (S ⧸ Ideal.span {w}) ≤ (depth M : WithBot ℕ∞))
    (hfree : ∀ m : M, ¬ Module.IsUnimodular (S ⧸ Ideal.span {w}) m) :
    ∃ X : MatrixFactorization S w, X.IsReduced ∧
      Nonempty (P.complex ≅
        PeriodicComplex.resolutionComplex (quotientPeriodicComplex.obj X) 1) := by
  have := P.finite_of_finite_complex_X_zero
  obtain ⟨X, hX, ⟨e⟩⟩ :=
    (exists_isReduced_quotientCokernel_iso_iff_ringKrullDim_le_depth_and_forall_not_isUnimodular
      hw M).2 ⟨hM, hfree⟩
  -- Both resolutions of `M` are minimal, so they are isomorphic.
  let Q := (quotientCokernelProjectiveResolution hw X).ofIso e
  have (i : ℕ) : Module.Finite (S ⧸ Ideal.span {w}) (Q.complex.X i) :=
    inferInstanceAs (Module.Finite _ ((quotientPeriodicComplex.obj X).X _))
  exact ⟨X, hX,
    ⟨P.isoOfMinimal Q hP (hX.isMinimal_quotientCokernelProjectiveResolution_complex hw)⟩⟩

/-- The depth step: if `dim R ≤ depth M + p + 1`, then the first syzygy `K` of `M` in a
resolution by finite projective modules satisfies `dim R ≤ depth K + p`. -/
private theorem ringKrullDim_le_depth_kernel (hw : w ∈ nonZeroDivisors S) {p : ℕ}
    (hM : ringKrullDim (S ⧸ Ideal.span {w}) ≤ ((depth M + (p + 1) : ℕ∞) : WithBot ℕ∞)) :
    ringKrullDim (S ⧸ Ideal.span {w}) ≤ ((depth (kernel (P.π.f 0)) + p : ℕ∞) : WithBot ℕ∞) := by
  -- The finite projective module `P₀` is Gorenstein-projective, hence maximal Cohen–Macaulay.
  have hP₀ : ringKrullDim (S ⧸ Ideal.span {w}) ≤ (depth (P.complex.X 0) : WithBot ℕ∞) := by
    have : Projective (P.complex.X 0) := P.projective 0
    exact (isGorensteinProjective_quotient_iff_ringKrullDim_le_depth hw _).1
      (isGorensteinProjective_of_projective _)
  have hS := kernelSequence_shortExact (P.π.f 0)
  have hK := depth_min_snd_trd_add_one_le_fst_of_exact (kernel.ι (P.π.f 0)).hom (P.π.f 0).hom
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hS.exact)
    ((ModuleCat.mono_iff_injective _).1 hS.mono_f) ((ModuleCat.epi_iff_surjective _).1 hS.epi_g)
  refine le_trans ?_ (WithBot.coe_le_coe.2 (add_le_add hK le_rfl))
  rw [← min_add_add_right, WithBot.coe_min]
  refine le_min (hP₀.trans (WithBot.coe_le_coe.2 le_self_add)) ?_
  -- The degree-zero term of `M` placed in degree zero is `M` itself.
  exact hM.trans_eq (by rw [add_assoc, add_comm (p : ℕ∞) 1]; rfl)

/-- **Eisenbud's periodicity theorem.** Let `S` be a regular local ring and `w` a non-zero-divisor
with `R = S/(w)` local, and let `M` be an `R`-module with `dim R ≤ depth M + p`. After dropping
its first `p + 1` terms, every minimal projective resolution `P` of `M` by finite modules is the
two-periodic resolution `⋯ ⟶ X₀' ⟶ X₁'` of the reduction modulo `w` of a reduced matrix
factorization `X` of `w`. -/
theorem exists_isReduced_nonempty_truncate_iterate_iso (hP : P.complex.IsMinimal)
    (hw : w ∈ nonZeroDivisors S) (p : ℕ)
    (hM : ringKrullDim (S ⧸ Ideal.span {w}) ≤ ((depth M + p : ℕ∞) : WithBot ℕ∞)) :
    ∃ X : MatrixFactorization S w, X.IsReduced ∧
      Nonempty (ChainComplex.truncate.obj^[p + 1] P.complex ≅
        PeriodicComplex.resolutionComplex (quotientPeriodicComplex.obj X) 1) := by
  induction p generalizing M with
  | zero =>
    -- `M` is maximal Cohen–Macaulay, so its first syzygy is one without free summands.
    rw [Nat.cast_zero, add_zero] at hM
    have := P.finite_of_finite_complex_X_zero
    have hK := ringKrullDim_le_depth_kernel P hw (p := 0)
      (hM.trans (WithBot.coe_le_coe.2 le_self_add))
    rw [Nat.cast_zero, add_zero] at hK
    have hfree (x : ↑(kernel (P.π.f 0))) : ¬ Module.IsUnimodular (S ⧸ Ideal.span {w}) x :=
      ((isGorensteinProjective_quotient_iff_ringKrullDim_le_depth hw M).2 hM)
        |>.not_isUnimodular_of_range_le_jacobson_smul
          (kernelSequence_shortExact (P.π.f 0))
          (P.range_kernel_ι_le_jacobson_smul hP) x
    obtain ⟨X, hX, ⟨e⟩⟩ :=
      exists_isReduced_nonempty_iso_resolutionComplex_of_forall_not_isUnimodular
        P.truncate (P.isMinimal_truncate_complex hP) hw hK hfree
    exact ⟨X, hX, ⟨eqToIso (by rw [zero_add, Function.iterate_one,
      ProjectiveResolution.truncate_complex]) ≪≫ e⟩⟩
  | succ p ih =>
    -- Pass to the first syzygy, whose depth bound needs one step fewer.
    obtain ⟨X, hX, ⟨e⟩⟩ := ih P.truncate (P.isMinimal_truncate_complex hP)
      (ringKrullDim_le_depth_kernel P hw (by simpa using hM))
    exact ⟨X, hX, ⟨eqToIso (by rw [Function.iterate_succ_apply,
      ProjectiveResolution.truncate_complex]) ≪≫ e⟩⟩

end TauCeti.MatrixFactorization

namespace CategoryTheory.ProjectiveResolution

open TauCeti TauCeti.MatrixFactorization

variable {S : Type u} [CommRing S] [IsRegularLocalRing S] {w : S}
  [IsLocalRing (S ⧸ Ideal.span {w})] {M : ModuleCat.{u} (S ⧸ Ideal.span {w})}
  (P : ProjectiveResolution M) [∀ i, Module.Finite (S ⧸ Ideal.span {w}) (P.complex.X i)]

/-- **Eventual two-periodicity with Eisenbud's bound.** Over `R = S/(w)`, for `S` regular local
and `w` a non-zero-divisor with `R` local, a minimal projective resolution by finite modules of a
module `M` with `dim R ≤ depth M + p` is periodic of period two after its first `p + 1` terms. -/
theorem hasPeriodicTail_of_ringKrullDim_le_depth_add (hP : P.complex.IsMinimal)
    (hw : w ∈ nonZeroDivisors S) (p : ℕ)
    (hM : ringKrullDim (S ⧸ Ideal.span {w}) ≤ ((depth M + p : ℕ∞) : WithBot ℕ∞)) :
    P.complex.HasPeriodicTail 2 (p + 1) := by
  obtain ⟨X, -, ⟨e⟩⟩ := exists_isReduced_nonempty_truncate_iterate_iso P hP hw p hM
  exact .of_iso_resolutionComplex two_pos e

/-- **Eventual two-periodicity.** Over `R = S/(w)`, for `S` regular local and `w` a
non-zero-divisor with `R` local, a minimal projective resolution by finite modules is periodic of
period two after its first `n + 1` terms whenever `dim R ≤ n`. -/
theorem hasPeriodicTail_of_ringKrullDim_le (hP : P.complex.IsMinimal)
    (hw : w ∈ nonZeroDivisors S) {n : ℕ} (hn : ringKrullDim (S ⧸ Ideal.span {w}) ≤ n) :
    P.complex.HasPeriodicTail 2 (n + 1) :=
  P.hasPeriodicTail_of_ringKrullDim_le_depth_add hP hw n
    (hn.trans (WithBot.coe_le_coe.2 le_add_self))

/-- **Periodicity from the start.** Over `R = S/(w)`, for `S` regular local and `w` a
non-zero-divisor with `R` local, a minimal projective resolution by finite modules of a maximal
Cohen–Macaulay module without nonzero free direct summands is periodic of period two from the
start. -/
theorem hasPeriodicTail_zero_of_forall_not_isUnimodular (hP : P.complex.IsMinimal)
    (hw : w ∈ nonZeroDivisors S)
    (hM : ringKrullDim (S ⧸ Ideal.span {w}) ≤ (depth M : WithBot ℕ∞))
    (hfree : ∀ m : M, ¬ Module.IsUnimodular (S ⧸ Ideal.span {w}) m) :
    P.complex.HasPeriodicTail 2 0 := by
  obtain ⟨X, -, ⟨e⟩⟩ :=
    exists_isReduced_nonempty_iso_resolutionComplex_of_forall_not_isUnimodular P hP hw hM hfree
  exact .of_iso_resolutionComplex two_pos e

end CategoryTheory.ProjectiveResolution

namespace ModuleCat

variable {S : Type u} [CommRing S] [IsRegularLocalRing S] {w : S}
  [IsLocalRing (S ⧸ Ideal.span {w})]

/-- **Eisenbud's eventual periodicity of minimal free resolutions.** Over `R = S/(w)`, for `S`
regular local and `w` a non-zero-divisor with `R` local, the minimal free resolution of a finitely
generated `R`-module is periodic of period two after its first `n + 1` terms whenever
`dim R ≤ n`. -/
theorem hasPeriodicTail_minimalFreeResolution_complex (M : ModuleCat.{u} (S ⧸ Ideal.span {w}))
    [Module.Finite (S ⧸ Ideal.span {w}) M] (hw : w ∈ nonZeroDivisors S) {n : ℕ}
    (hn : ringKrullDim (S ⧸ Ideal.span {w}) ≤ n) :
    (minimalFreeResolution M).complex.HasPeriodicTail 2 (n + 1) :=
  (minimalFreeResolution M).hasPeriodicTail_of_ringKrullDim_le
    (isMinimal_minimalFreeResolution_complex M) hw hn

end ModuleCat
