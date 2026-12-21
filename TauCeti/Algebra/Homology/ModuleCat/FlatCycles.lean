/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Homology.CyclesComplex
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.RingTheory.Flat.Extensions
import TauCeti.CategoryTheory.Exact.HomologicalComplex

/-!
# Flat cycles in complexes of modules

This file collects flatness criteria for the cycles `Z_i(K)` and cycle cokernels `K_i / Z_i(K)`
of complexes of modules over a commutative ring `R`.

* **Exact tails** (`CochainComplex.flat_cycles_of_exactAt_of_flat_cycles`): flatness propagates
  from the cycles in an upper degree to those in a lower degree if the intervening terms are
  flat and the complex is exact in the degrees into which their differentials land. No bound on
  the complex is required.

* **Exact tails of bounded-above cochain complexes**
  (`CochainComplex.flat_cycles_of_exactAt_of_isStrictlyLE` and
  `CochainComplex.flat_opcycles_of_exactAt_of_isStrictlyLE`): in a bounded-above complex of flat
  modules, the cycles in degree `i` are flat if the complex is exact in all degrees strictly
  greater than `i` (no exactness in degree `i` is required); if exactness also holds in degree `i`,
  its opcycles are flat as well. This is the dimension-shifting step used when cutting off flat
  resolutions: the acyclic mapping cone of a quasi-isomorphism between bounded-above flat complexes
  has flat cycles. Only the terms at or above the cycle degree (strictly above the opcycle degree)
  need to be flat; nothing is assumed about the remaining terms.

* **Degreewise cycle and homology extensions**
  (`HomologicalComplex.flat_cyclesComplexShortComplex_X₁_X`,
  `HomologicalComplex.flat_cyclesComplexShortComplex_X₂_X`,
  `HomologicalComplex.flat_cyclesComplexShortComplex_X₃_X`,
  `HomologicalComplex.flat_map_eval_X₂`,
  `HomologicalComplex.flat_map_eval_X₃`,
  `HomologicalComplex.flat_cycles_of_flat_X_of_flat_cokernel`,
  `HomologicalComplex.flat_cycles_iff_flat_cokernel_iCycles_of_flat_homology`): for an arbitrary
  complex `K`, flatness of `Z_q(K)`, `K_q`, and `K_q / Z_q(K)` transfers to the terms of
  `K.cyclesComplexShortComplex` and its degreewise evaluations; the short exact sequence
  `0 ⟶ Z_q(K) ⟶ K_q ⟶ K_q / Z_q(K) ⟶ 0` makes `Z_q(K)` flat whenever `K_q` and `K_q / Z_q(K)` are
  flat; and for `c.Rel i j` the presentation `0 ⟶ K_i / Z_i(K) ⟶ Z_j(K) ⟶ H_j(K) ⟶ 0` shows that
  when `H_j(K)` is flat, `Z_j(K)` is flat if and only if `K_i / Z_i(K)` is flat.

* **Exactness modulo ideals** (`HomologicalComplex.flat_opcycles_of_lTensor_quotient_exact`):
  when `K` is exact at `k` and flat in degree `k`, its opcycles at `k` are flat if the differentials
  through its predecessor stay exact modulo every finitely generated ideal. With
  exactness at the next degree `l`, the opcycles at `k` identify with the cycles at `l`.
  The test works without boundedness and includes initial and terminal degrees when the shape
  permits them. The integer-indexed version
  `CochainComplex.flat_cycles_of_isLE_of_lTensor_quotient_exact` uses one such test and exactness
  above the indicated cycle degree.

* **Nonnegative chain complexes with flat homology**
  (`ChainComplex.flat_cokernel_iCycles_of_flat_homology`,
  `ChainComplex.flat_cycles_of_flat_homology`): in a chain complex indexed by `ℕ`, flatness of the
  terms and homology below degree `p` (at most `p` for `Z_p(K)`) implies flatness of `K_p / Z_p(K)`
  and `Z_p(K)` by induction on degree.

## References

* R. Hartshorne, *Algebraic Geometry*, Lemma III.12.3.
* D. Mumford, *Abelian Varieties*, §5, the lemma on complexes of flat modules.
* The opcycle and cycle quotient tests and exact interval descent adapt the flat-cycle criteria
  of Axel Delaval, Jie Xu, and Shitan Xu in the
  Jacobian formalization's
  [FlatCycles](https://github.com/frenzymath/Jacobian-Challenge/blob/c4254cce15b3e284a0a3ae1d73936f2ee195d272/Jacobian/Algebra/Homology/CochainComplex/FlatCycles.lean).
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

universe u v

namespace CochainComplex

variable {R : Type u} [CommRing R]

/-- Flatness of cycles propagates down through an exact tail of flat terms. -/
theorem flat_cycles_of_exactAt_of_flat_cycles (K : CochainComplex (ModuleCat.{v} R) ℤ)
    {i j : ℤ} (hij : i ≤ j) (hFlat : ∀ k, i ≤ k → k < j → Module.Flat R (K.X k))
    (hK : ∀ k, i < k → k ≤ j → K.ExactAt k) (h : Module.Flat R (K.cycles j)) :
    Module.Flat R (K.cycles i) := by
  suffices ∀ k ≤ j, i ≤ k → Module.Flat R (K.cycles k) from this i hij le_rfl
  intro k hk
  induction k, hk using Int.leInductionDown with
  | base => exact fun _ ↦ h
  | pred k hk ih =>
    intro hik
    have := ih (by omega)
    have := hFlat (k - 1) hik (by omega)
    have hS := K.cyclesShortComplex_shortExact (k - 1) k (by simp) (hK k (by omega) hk)
    rw [K.cyclesShortComplex_def] at hS
    exact Function.Exact.flat_left_of_injective_of_surjective
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hS.exact)
      hS.moduleCat_injective_f hS.moduleCat_surjective_g

/-- In a bounded-above complex flat in degrees `≥ i`, exactness strictly above `i` makes its
cycles in degree `i` flat. Exactness in degree `i` itself is not needed. -/
theorem flat_cycles_of_exactAt_of_isStrictlyLE (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (n i : ℤ) [K.IsStrictlyLE n] (hFlat : ∀ j, i ≤ j → Module.Flat R (K.X j))
    (hK : ∀ j, i < j → K.ExactAt j) : Module.Flat R (K.cycles i) := by
  let j := max i (n + 1)
  have : Subsingleton (K.X j) := ModuleCat.subsingleton_of_isZero
    (K.isZero_of_isStrictlyLE n j (by dsimp [j]; omega))
  have : Subsingleton (K.cycles j) :=
    (ModuleCat.mono_iff_injective (K.iCycles j)).1 inferInstance |>.subsingleton
  exact K.flat_cycles_of_exactAt_of_flat_cycles (j := j) (le_max_left _ _) (fun k hk _ ↦ hFlat k hk)
    (fun k hk _ ↦ hK k hk) inferInstance

/-- In a bounded-above complex flat in degrees `> i` and exact in degrees `≥ i`, the quotient
in degree `i` by incoming boundaries is flat. This is the term introduced by canonical
truncation from below. -/
theorem flat_opcycles_of_exactAt_of_isStrictlyLE (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (n i : ℤ) [K.IsStrictlyLE n] (hFlat : ∀ j, i < j → Module.Flat R (K.X j))
    (hK : ∀ j, i ≤ j → K.ExactAt j) : Module.Flat R (K.opcycles i) := by
  have : Module.Flat R (K.cycles (i + 1)) :=
    K.flat_cycles_of_exactAt_of_isStrictlyLE n (i + 1)
      (fun j hj ↦ hFlat j (by omega)) (fun j hj ↦ hK j (by omega))
  -- Exactness in degree `i` identifies the kernel of the differential with incoming boundaries;
  -- corestricting the outgoing differential to cycles does not change its kernel.
  have hE := (K.exactAt_iff' (i - 1) i (i + 1) (by simp) (by simp)).mp (hK i le_rfl)
  have hS := K.exact_toCycles (i + 1) (K.d (i - 1) i) (K.d_comp_d _ _ _) hE
  have : Epi (K.toCycles i (i + 1)) :=
    HomologicalComplex.epi_toCycles_of_exactAt (hK (i + 1) (by omega)) (by simp)
  -- Both `opcycles i` and `cycles (i + 1)` are cokernels of `d (i - 1) i`.
  let e : K.opcycles i ≅ K.cycles (i + 1) :=
    (K.opcyclesIsCokernel (i - 1) i (by simp)).coconePointUniqueUpToIso hS.gIsCokernel
  exact Module.Flat.of_linearEquiv e.toLinearEquiv

end CochainComplex

namespace HomologicalComplex

variable {R : Type u} [CommRing R]

/-- A tensorized differential factors through the tensor of the target cycles. -/
private theorem lTensor_d_eq_comp {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{v} R) c) (N : Type*) [AddCommGroup N] [Module R N]
    (j k : ι) : (K.d j k).hom.lTensor N =
      ((K.iCycles k).hom.lTensor N).comp ((K.toCycles j k).hom.lTensor N) := by
  rw [← LinearMap.lTensor_comp, ← ModuleCat.hom_comp, K.toCycles_i]

/-- In a complex exact at `k` with flat term `K.X k`, the opcycles in degree `k` are flat if
the preceding pair of differentials stays exact after tensoring with quotients by finitely
generated ideals. -/
theorem flat_opcycles_of_lTensor_quotient_exact {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{v} R) c) {i j k : ι}
    (hjk : c.prev k = j) (hk : K.ExactAt k) [Module.Flat R (K.X k)]
    (hI : ∀ ⦃I : Ideal R⦄, I.FG → Function.Exact
      ((K.d i j).hom.lTensor (R ⧸ I)) ((K.d j k).hom.lTensor (R ⧸ I))) :
    Module.Flat R (K.opcycles k) := by
  have hS := K.shortExact_mk_iCycles_pOpcycles k hk
  have hep := HomologicalComplex.epi_toCycles_of_exactAt hk hjk
  refine Module.Flat.of_exact_of_lTensor_quotient_injective (K.iCycles k).hom
    (K.pOpcycles k).hom ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      hS.exact) hS.moduleCat_surjective_g fun I hfg ↦ ?_
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective (R ⧸ I)
    ((ModuleCat.epi_iff_surjective _).mp hep) x
  have hy : (K.d j k).hom.lTensor (R ⧸ I) y = 0 := by
    rwa [K.lTensor_d_eq_comp, LinearMap.comp_apply]
  obtain ⟨z, rfl⟩ := (hI hfg y).mp hy
  have hzero : (K.toCycles j k).hom.comp (K.d i j).hom = 0 := by
    rw [← ModuleCat.hom_comp, K.d_toCycles, ModuleCat.hom_zero]
  simp [← LinearMap.lTensor_comp_apply, hzero]

/-- If `K` is exact at `k` and `l`, the term at `k` is flat, and the differentials through `j`
stay exact after tensoring with quotients by finitely generated ideals, then the cycles at `l`
are flat. Here `j` precedes `k` and `l` immediately succeeds `k`. -/
theorem flat_cycles_of_lTensor_quotient_exact {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{v} R) c) {i j k l : ι}
    (hjk : c.prev k = j) (hkl : c.Rel k l) (hk : K.ExactAt k) (hl : K.ExactAt l)
    [Module.Flat R (K.X k)]
    (hI : ∀ ⦃I : Ideal R⦄, I.FG → Function.Exact
      ((K.d i j).hom.lTensor (R ⧸ I)) ((K.d j k).hom.lTensor (R ⧸ I))) :
    Module.Flat R (K.cycles l) := by
  have := K.flat_opcycles_of_lTensor_quotient_exact hjk hk hI
  have := K.isIso_opcyclesToCycles hkl hk hl
  exact Module.Flat.of_linearEquiv (asIso (K.opcyclesToCycles k l)).symm.toLinearEquiv

end HomologicalComplex

namespace CochainComplex

variable {R : Type u} [CommRing R]

/-- In a cochain complex exact strictly above `n`, flatness of the next three terms can be
used to descend flatness from degree `n + 3` to the cycles in degree `n`. Exactness modulo
finitely generated ideals in degree `n + 1` supplies the initial flatness. -/
theorem flat_cycles_of_isLE_of_lTensor_quotient_exact (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (n : ℤ) [K.IsLE n] (hFlat : ∀ i, n ≤ i → i < n + 3 → Module.Flat R (K.X i))
    (hI : ∀ ⦃I : Ideal R⦄, I.FG → Function.Exact
      ((K.d n (n + 1)).hom.lTensor (R ⧸ I))
      ((K.d (n + 1) (n + 1 + 1)).hom.lTensor (R ⧸ I))) :
    Module.Flat R (K.cycles n) := by
  have := hFlat (n + 1 + 1) (by omega) (by omega)
  have h : Module.Flat R (K.cycles (n + 1 + 1 + 1)) :=
    K.flat_cycles_of_lTensor_quotient_exact (by simp) (by simp)
      (K.exactAt_of_isLE n _ (by omega)) (K.exactAt_of_isLE n _ (by omega)) hI
  exact K.flat_cycles_of_exactAt_of_flat_cycles (by omega)
    (fun i hi hi' ↦ hFlat i hi (by omega)) (fun i hi _ ↦ K.exactAt_of_isLE n i hi) h

end CochainComplex

namespace HomologicalComplex

variable {R : Type u} [CommRing R]

/-- The degree-`q` term of `K.cyclesComplexShortComplex.X₁` is flat when `K.cycles q` is flat. -/
instance flat_cyclesComplexShortComplex_X₁_X {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{v} R) c) (q : ι) [Module.Flat R (K.cycles q)] :
    Module.Flat R (K.cyclesComplexShortComplex.X₁.X q) := by
  rw [cyclesComplexShortComplex_X₁, graded_X]
  infer_instance

/-- The degree-`q` term of `K.cyclesComplexShortComplex.X₂` is flat when `K.X q` is flat. -/
instance flat_cyclesComplexShortComplex_X₂_X {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{v} R) c) (q : ι) [Module.Flat R (K.X q)] :
    Module.Flat R (K.cyclesComplexShortComplex.X₂.X q) := by
  rw [cyclesComplexShortComplex_X₂]
  infer_instance

/-- The degree-`q` term of `K.cyclesComplexShortComplex.X₃` is flat when
`cokernel (K.iCycles q)` is flat. -/
instance flat_cyclesComplexShortComplex_X₃_X {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{v} R) c) (q : ι)
    [Module.Flat R (cokernel (K.iCycles q) : ModuleCat.{v} R)] :
    Module.Flat R (K.cyclesComplexShortComplex.X₃.X q) := by
  rw [cyclesComplexShortComplex_X₃, graded_X]
  infer_instance

/-- The middle term of `S.map (eval _ _ q)` is flat when `S.X₂.X q` is flat. -/
instance flat_map_eval_X₂ {ι : Type*} {c : ComplexShape ι}
    (S : ShortComplex (HomologicalComplex (ModuleCat.{v} R) c)) (q : ι)
    [Module.Flat R (S.X₂.X q)] :
    Module.Flat R (S.map (eval _ _ q)).X₂ := by
  rw [ShortComplex.map_X₂, eval_obj]
  infer_instance

/-- The third term of `S.map (eval _ _ q)` is flat when `S.X₃.X q` is flat. -/
instance flat_map_eval_X₃ {ι : Type*} {c : ComplexShape ι}
    (S : ShortComplex (HomologicalComplex (ModuleCat.{v} R) c)) (q : ι)
    [Module.Flat R (S.X₃.X q)] :
    Module.Flat R (S.map (eval _ _ q)).X₃ := by
  rw [ShortComplex.map_X₃, eval_obj]
  infer_instance

/-- If `K_q` and `K_q / Z_q(K)` are flat, then the cycles `Z_q(K)` are flat. -/
theorem flat_cycles_of_flat_X_of_flat_cokernel {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{v} R) c) (q : ι)
    [Module.Flat R (K.X q)] [Module.Flat R (cokernel (K.iCycles q) : ModuleCat.{v} R)] :
    Module.Flat R (K.cycles q) := by
  have hS := (shortExact_iff_degreewise_shortExact _).1 K.cyclesComplexShortComplex_shortExact q
  have hX₁ : Module.Flat R (K.cyclesComplexShortComplex.map (eval _ _ q)).X₁ :=
    Function.Exact.flat_left_of_injective_of_surjective
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hS.exact)
      hS.moduleCat_injective_f hS.moduleCat_surjective_g
  rw [ShortComplex.map_X₁, eval_obj, cyclesComplexShortComplex_X₁, graded_X] at hX₁
  exact hX₁

/-- For `c.Rel i j`, if the homology `H_j(K)` is flat, then the cycles `Z_j(K)` are flat if and
only if the cycle cokernel `K_i / Z_i(K)` is flat. -/
theorem flat_cycles_iff_flat_cokernel_iCycles_of_flat_homology {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{v} R) c) (i j : ι) (hij : c.Rel i j)
    [Module.Flat R (K.homology j)] :
    Module.Flat R (K.cycles j) ↔ Module.Flat R (cokernel (K.iCycles i) : ModuleCat.{v} R) := by
  have hS := K.homologyPresentation_shortExact i j hij
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have : Module.Flat R (K.homologyPresentation i j hij).X₂ :=
      Module.Flat.of_linearEquiv (K.homologyPresentationX₂Iso i j hij).toLinearEquiv
    have : Module.Flat R (K.homologyPresentation i j hij).X₁ :=
      Function.Exact.flat_left_of_injective_of_surjective
        ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hS.exact)
        hS.moduleCat_injective_f hS.moduleCat_surjective_g
    exact Module.Flat.of_linearEquiv (K.homologyPresentationX₁Iso i j hij).symm.toLinearEquiv
  · have : Module.Flat R (K.homologyPresentation i j hij).X₁ :=
      Module.Flat.of_linearEquiv (K.homologyPresentationX₁Iso i j hij).toLinearEquiv
    have : Module.Flat R (K.homologyPresentation i j hij).X₂ :=
      Function.Exact.flat_of_injective_of_surjective
        ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hS.exact)
        hS.moduleCat_injective_f hS.moduleCat_surjective_g
    exact Module.Flat.of_linearEquiv (K.homologyPresentationX₂Iso i j hij).symm.toLinearEquiv

end HomologicalComplex

namespace ChainComplex

variable {R : Type u} [CommRing R]

/-- In a nonnegative chain complex whose terms and homology below degree `p` are flat, the cycle
cokernel `K_p / Z_p(K)` is flat. -/
theorem flat_cokernel_iCycles_of_flat_homology (K : ChainComplex (ModuleCat.{v} R) ℕ) (p : ℕ)
    (hX : ∀ q < p, Module.Flat R (K.X q)) (hH : ∀ q < p, Module.Flat R (K.homology q)) :
    Module.Flat R (cokernel (K.iCycles p) : ModuleCat.{v} R) := by
  induction p with
  | zero =>
    have h0 : IsZero (cokernel (K.iCycles 0)) := by
      have := K.isIso_iCycles 0 _ rfl (K.shape 0 _ (by simp))
      exact isZero_cokernel_of_epi _
    have := ModuleCat.subsingleton_of_isZero h0
    exact Module.Flat.of_free
  | succ p ih =>
    have := hX p (Nat.lt_succ_self p)
    have := hH p (Nat.lt_succ_self p)
    have := ih (fun q hq ↦ hX q (Nat.lt_succ_of_lt hq)) (fun q hq ↦ hH q (Nat.lt_succ_of_lt hq))
    have : Module.Flat R (K.cycles p) := K.flat_cycles_of_flat_X_of_flat_cokernel p
    exact (K.flat_cycles_iff_flat_cokernel_iCycles_of_flat_homology (p + 1) p (by simp)).1
      inferInstance

/-- In a nonnegative chain complex whose terms through degree `p` and homology below degree `p`
are flat, the cycles `Z_p(K)` are flat. -/
theorem flat_cycles_of_flat_homology (K : ChainComplex (ModuleCat.{v} R) ℕ) (p : ℕ)
    (hX : ∀ q ≤ p, Module.Flat R (K.X q)) (hH : ∀ q < p, Module.Flat R (K.homology q)) :
    Module.Flat R (K.cycles p) := by
  have := hX p le_rfl
  have := K.flat_cokernel_iCycles_of_flat_homology p (fun q hq ↦ hX q hq.le) hH
  exact K.flat_cycles_of_flat_X_of_flat_cokernel p

end ChainComplex
