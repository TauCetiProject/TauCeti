/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Homology
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.TwistedCellularComparison
public import TauCeti.AlgebraicTopology.DGLocalSystem.SecondPage

/-!
# The second page of Brown's spectral sequence is cellular homology with local coefficients

Let `C ⊆ X` be a CW complex containing the path component of `b`, with Moore paths `τ n j` from `b`
to the centres of its cells, and let `m` be the twisting cocycle of Brown's model of `C`
(`TauCeti.brownModel`), with one generator for each cell. For a DG local system `𝓕` on `(X, b)`,
the classical complex of `m` on `H^k(𝓕)` (`TauCeti.RowFiniteTwistingCocycle.indexCohomologyComplex`)
has in degree `n` the finitely supported families indexed by the `n`-cells with values in `H^k(𝓕)`,
and its differential is the matrix of the actions of `(-1)^k m_{x,y}` on `H^k(𝓕)`.

Let `L` be a classical local system on `X` whose fibre at `b` is identified with `H^k(𝓕)`, as a
representation of the fundamental group, by an equivalence `e`. The cellular chains of `C` with
coefficients in the restriction of `L` (`TauCeti.twistedCellularChainComplex`) have one copy of the
fibre of `L` over the centre of each cell (`TauCeti.twistedCellularChainGroupIso`). Sending the
family supported at an `n`-cell `x` with value `v` to `ε_n` times the summand of `x` with
coefficient `T_x (e⁻¹ v)`, the transport of `e⁻¹ v` from `b` to the centre of `x`
(`TauCeti.cellCenterTransport`), is an isomorphism in each degree
(`TauCeti.brownModelIndexCohomologyXEquiv`), for the sign `ε_n = (-1)^(n(n-1)/2) (-1)^(k n)`. These
isomorphisms commute with the differentials
(`TauCeti.twistedCellularDifferential_brownModelIndexCohomologyXEquiv`): the cellular differential
of Brown's model out of an `(n + 1)`-cell is `(-1)^n` times the matrix of the entries of `m`
(`TauCeti.twistedCellularDifferential_twistedCellularChainGroupIso_inv_ι`), and the signs `ε_n`
turn `(-1)^n` into the factor `(-1)^k` of the classical complex. So the classical complex of
Brown's cocycle, which is indexed by `ℤ` and vanishes in negative degrees, has the cellular
homology of `C` with coefficients in `L` (`TauCeti.brownModelIndexCohomologyHomologyIso`).

Applied to the DG module of the chains on the fibre of a map `p : E → X`, whose classical
complex computes the second page of the Serre spectral sequence of `p` through Brown's model
(`TauCeti.brownModelSerreSecondPageXIso`), this identifies that second page with the homology of
`C` with local coefficients in the homology of the fibre
(`TauCeti.brownModelSerreSecondPageXIsoTwistedHomology`), `E²_{s,t} ≅ H_s(C; H_t(F))`, through the
cellular–singular comparison with local coefficients
(`TauCeti.twistedCellularSingularHomologyIso`). On a path-connected space such a local system `L`
is `TauCeti.DGRightModuleCat.cohomologyLocalSystem`, with
`TauCeti.DGRightModuleCat.cohomologyLocalSystemMonodromyEquiv` as `e`.

## Main definitions

* `TauCeti.brownModelIndexCohomologyXEquiv`: the classical complex of Brown's cocycle on `H^k(𝓕)`
  in degree `n` is the cellular chain group of `C` with coefficients in `L`.
* `TauCeti.brownModelIndexCohomologyHomologyIso`: the homology of the classical complex of Brown's
  cocycle is the cellular homology of `C` with local coefficients.
* `TauCeti.brownModelSerreSecondPageXIsoTwistedHomology`: the second page of the Serre spectral
  sequence is the homology of `C` with local coefficients in the homology of the fibre.

## Main results

* `TauCeti.brownModelIndexCohomologyXEquiv_single`: the value of the identification on the family
  supported at one cell.
* `TauCeti.twistedCellularDifferential_brownModelIndexCohomologyXEquiv`: the identifications
  commute with the differentials.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 3 (Theorem 3.3.5) and
  §7.2 (Theorem 7.2.1).
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex MulOpposite

namespace TauCeti

open MooreReplacement RowFiniteTwistingCocycle

variable {X : TopCat.{0}} [T2Space X] {b : X} {C : Set X} [CWComplex C]
  (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween X b (map n j 0))
  {R : Type} [CommRing R] {L : LocalCoefficientSystem.{0, 0, 0} R X} {H : Type*}
  (hC : pathComponent b ⊆ C)
  {M : Type} [AddCommGroup M] [Module R M] [Module (loopChainAlgebra X b R)ᵐᵒᵖ M]
  [IsScalarTower R (loopChainAlgebra X b R)ᵐᵒᵖ M] {ℳ : ℤ → Submodule R M}
  [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul
    (InternalGrading.ofDecomposition (cubicalChainGrading (MooreLoopSpace X b) R)).opposite.piece ℳ]
  {dM : M →ₗ[R] M} {hM : IsDGRightModule (loopChain_isDGAlgebra X b R) ℳ dM} {k : ℤ}
  (e : (L.monodromyRepresentation b).Equiv (hM.cohomologyGradingRepresentation k))

/-- The generators of index `q = n` of Brown's model of `C` are the `n`-cells of `C`. -/
private def generatorCellEquiv {q : ℤ} {n : ℕ} (hq : q = n) :
    {x : Σ n, cell C n // (x.1 : ℤ) = q} ≃ cell C n :=
  (Equiv.subtypeEquivRight fun _ ↦ by rw [hq, Nat.cast_inj]).trans (Equiv.sigmaSubtype n)

omit [T2Space X] in
private theorem generatorCellEquiv_symm_apply {q : ℤ} {n : ℕ} (hq : q = n) (j : cell C n) :
    (generatorCellEquiv hq).symm j = ⟨⟨n, j⟩, hq.symm⟩ :=
  (rfl)

omit [T2Space X] in
private theorem generatorCellEquiv_apply {q : ℤ} {n : ℕ} (hq : q = n) (j : cell C n) :
    generatorCellEquiv hq ⟨⟨n, j⟩, hq.symm⟩ = j :=
  (rfl)

/-- The sign `ε_n = (-1)^(n choose 2) (-1)^(k n)` of the cellular summands in degree `n`. -/
private def cellSign (k : ℤ) (n : ℕ) : ℤˣ :=
  (-1) ^ n.choose 2 * k.negOnePow ^ n

/-- The signs `ε_n` turn the sign `(-1)^n` of the cellular differential out of the `(n + 1)`-cells
into the sign `(-1)^k` of the classical complex. -/
private theorem cellSign_succ_mul (k : ℤ) (n : ℕ) :
    cellSign k (n + 1) * (-1) ^ n = cellSign k n * k.negOnePow := by
  -- `(n + 1) choose 2 = (n choose 2) + n`, and `((-1)^n)^2 = 1`.
  calc cellSign k (n + 1) * (-1) ^ n
      = (-1) ^ n.choose 2 * k.negOnePow ^ n * k.negOnePow * ((-1) ^ n * (-1) ^ n) := by
        simp only [cellSign, Nat.choose_succ_succ', Nat.choose_one_right, Nat.reduceAdd, pow_add,
          pow_succ]
        simp only [mul_comm, mul_left_comm, mul_assoc]
    _ = cellSign k n * k.negOnePow := by rw [Int.units_mul_self, mul_one, cellSign]

/-- The sign `(-1)^n`, acting on a module over `R`, is the action of the unit `(-1)^n` of `ℤ`. -/
private theorem neg_one_pow_smul_eq_units_smul {N : Type*} [AddCommGroup N] [Module R N] (n : ℕ)
    (z : N) : (-1 : R) ^ n • z = ((-1 : ℤˣ) ^ n) • z := by
  rw [Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    ← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- On the summand of an `n`-cell `j`: a class `v ∈ H^k(𝓕)` goes to `ε_n T_j (e⁻¹ v)`. -/
private def summandIso (n : ℕ) (j : cell C n) :
    ModuleCat.of R (hM.cohomologyGrading k) ≅
      ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).obj L).obj
        (FundamentalGroupoid.mk
          ⟨map n j 0, openCell_subset_complex n j (map_zero_mem_openCell n j)⟩) :=
  -- The fibre of the restriction of `L` over the centre of `j` is the fibre of `L` there.
  (e.symm.toLinearEquiv ≪≫ₗ DistribMulAction.toLinearEquiv R _ (cellSign k n)).toModuleIso ≪≫
    (asIso (L.map (cellCenterTransport τ n j)) :
      L.obj (FundamentalGroupoid.mk b) ≅ L.obj (FundamentalGroupoid.mk (map n j 0 : X)))

private theorem summandIso_hom_apply (n : ℕ) (j : cell C n) (v : hM.cohomologyGrading k) :
    (summandIso τ e n j).hom v = cellSign k n • L.map (cellCenterTransport τ n j) (e.symm v) := by
  -- By definition, `(summandIso τ e n j).hom v` is `T_j (ε_n • e⁻¹ v)`.
  exact map_zsmul_unit (L.map (cellCenterTransport τ n j)).hom (cellSign k n) (e.symm v)

/-- **The classical complex of Brown's cocycle is the cellular chain group, degreewise.** The
finitely supported families indexed by the generators of index `q = n` of Brown's model with values
in `H^k(𝓕)` are identified with the cellular chain group of `C` in degree `n` with coefficients in
the restriction of `L`: the family supported at an `n`-cell `x` with value `v` goes to `ε_n` times
the coefficient `T_x (e⁻¹ v)` in the summand of `x`, for the transport `T_x` of
`TauCeti.cellCenterTransport` and the sign `ε_n = (-1)^(n choose 2) (-1)^(k n)`
(`TauCeti.brownModelIndexCohomologyXEquiv_single`). -/
def brownModelIndexCohomologyXEquiv {q : ℤ} {n : ℕ} (hq : q = n) :
    ({x : Σ n, cell C n // (x.1 : ℤ) = q} →₀ hM.cohomologyGrading k) ≃ₗ[R]
      twistedCellularChainGroup C
        ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).obj L)
        n :=
  Finsupp.domLCongr (generatorCellEquiv hq) ≪≫ₗ
    (ModuleCat.coprodLinearEquivFinsupp (ModuleCat.of R (hM.cohomologyGrading k)) (cell C n)).symm
      ≪≫ₗ
    (Sigma.mapIso (summandIso τ e n)).toLinearEquiv ≪≫ₗ
    (twistedCellularChainGroupIso C
      ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).obj L)
        n).symm.toLinearEquiv

/-- **The identification of the classical complex with the cellular chains on one cell**: the
family supported at the generator of an `n`-cell `j` with value `v ∈ H^k(𝓕)` goes to
`ε_n = (-1)^(n choose 2) (-1)^(k n)` times the coefficient `T_j (e⁻¹ v)` in the summand of `j` of
the cellular chain group (`TauCeti.twistedCellularChainGroupIso`), where `T_j` is the transport
`TauCeti.cellCenterTransport` from `b` to the centre of `j`. -/
theorem brownModelIndexCohomologyXEquiv_single {q : ℤ} {n : ℕ} (hq : q = n) (j : cell C n)
    (v : hM.cohomologyGrading k) :
    brownModelIndexCohomologyXEquiv τ e hq (Finsupp.single ⟨⟨n, j⟩, hq.symm⟩ v) =
      ((-1) ^ n.choose 2 * k.negOnePow ^ n : ℤˣ) •
        (twistedCellularChainGroupIso C ((LocalCoefficientSystem.pullback (X := TopCat.of C)
          (ContinuousMap.subtypeVal C)).obj L) n).inv
          (Sigma.ι (fun j : cell C n ↦ L.obj (FundamentalGroupoid.mk (map n j 0 : X))) j
            (L.map (cellCenterTransport τ n j) (e.symm v))) := by
  rw [brownModelIndexCohomologyXEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, Finsupp.domLCongr_single, generatorCellEquiv_apply,
    ModuleCat.coprodLinearEquivFinsupp_symm_single, Iso.toLinearEquiv_apply,
    Iso.toLinearEquiv_apply, Iso.symm_hom]
  have h := ConcreteCategory.congr_hom (Sigma.ι_mapIso_hom (summandIso τ e n) j) v
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, summandIso_hom_apply] at h
  rw [h]
  -- The summands of the restriction of `L` are those of `L`, by definition of the pullback.
  exact (congrArg _ (map_zsmul_unit _ _ _)).trans (map_zsmul_unit _ _ _)

variable (H) in
/-- **The cellular differential is the classical differential of Brown's cocycle.** Under the
identifications `TauCeti.brownModelIndexCohomologyXEquiv` of the classical complex of Brown's
cocycle on `H^k(𝓕)` with the cellular chains of `C` with coefficients in `L`, the cellular
differential out of degree `n + 1` is the differential
`TauCeti.RowFiniteTwistingCocycle.indexCohomologyD` of the classical complex, the matrix of the
actions of `(-1)^k m_{x,y}`. -/
theorem twistedCellularDifferential_brownModelIndexCohomologyXEquiv (n : ℕ)
    (c : {x : Σ n, cell C n // (x.1 : ℤ) = n + 1} →₀ hM.cohomologyGrading k) :
    twistedCellularDifferential C
        ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).obj L) n
        (brownModelIndexCohomologyXEquiv τ e (Nat.cast_succ n).symm c) =
      brownModelIndexCohomologyXEquiv τ e rfl
        (indexCohomologyD hM (fun _ _ h ↦ brownModel_cocycle_m_eq_zero (H := H) τ hC h) k n c) := by
  induction c using Finsupp.induction_linear with
  -- The generic `map_zero`, `map_add` and `map_sum` time out searching for the classes of the
  -- maps involved, so the additivity of each map is applied through its own namespace.
  | zero =>
    rw [LinearEquiv.map_zero, (indexCohomologyD hM _ k n).map_zero, LinearEquiv.map_zero]
    exact (twistedCellularDifferential C _ n).hom.map_zero
  | add c c' hc hc' =>
    rw [LinearEquiv.map_add, (indexCohomologyD hM _ k n).map_add, LinearEquiv.map_add, ← hc,
      ← hc']
    exact (twistedCellularDifferential C _ n).hom.map_add _ _
  | single x v =>
    obtain ⟨⟨d, x⟩, hx⟩ := x
    obtain rfl : d = n + 1 := by have h : (d : ℤ) = n + 1 := hx; omega
    -- The cells of dimension `n` in the row of `x`.
    have hT : ∀ y ∉ ((brownModel H R τ hC).cocycle.m ⟨n + 1, x⟩).support.preimage (Sigma.mk n)
        sigma_mk_injective.injOn |>.map
          (generatorCellEquiv (C := C) (rfl : (n : ℤ) = n)).symm.toEmbedding,
        (brownModel H R τ hC).cocycle.m ⟨n + 1, x⟩ y = 0 := by
      rintro ⟨⟨d', y⟩, hy⟩ hyS
      obtain rfl : d' = n := Nat.cast_injective hy
      refine Finsupp.notMem_support_iff.1 fun h ↦ hyS (Finset.mem_map.2 ⟨y, ?_, rfl⟩)
      exact Finset.mem_preimage.2 h
    have hsum : ∀ (s : Finset (cell C n))
        (g : cell C n → {x : Σ n, cell C n // (x.1 : ℤ) = n} →₀ hM.cohomologyGrading k),
        brownModelIndexCohomologyXEquiv τ e rfl (∑ y ∈ s, g y) =
          ∑ y ∈ s, brownModelIndexCohomologyXEquiv τ e rfl (g y) := by
      classical
      intro s g
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, LinearEquiv.map_zero]
      | insert y s hy ih =>
        rw [Finset.sum_insert hy, Finset.sum_insert hy, LinearEquiv.map_add, ih]
    rw [indexCohomologyD_single_eq_sum hM _ k n _ _ hT, Finset.sum_map, hsum,
      brownModelIndexCohomologyXEquiv_single, map_zsmul_unit,
      twistedCellularDifferential_twistedCellularChainGroupIso_inv_ι (H := H) τ hC]
    rw [neg_one_pow_smul_eq_units_smul, smul_smul,
      show ((-1) ^ (n + 1).choose 2 * k.negOnePow ^ (n + 1) : ℤˣ) = cellSign k (n + 1) from rfl,
      cellSign_succ_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Equiv.coe_toEmbedding, generatorCellEquiv_symm_apply,
      brownModelIndexCohomologyXEquiv_single, symm_indexCohomologyEntry_apply, map_zsmul_unit,
      map_zsmul_unit, op_smul_eq_classicalAction, cellSign, mul_smul]
    -- The summands of the restriction of `L` are those of `L`, by definition of the pullback.
    exact congrArg _ (map_zsmul_unit _ _ _).symm

variable (H) in
/-- The degreewise identification `TauCeti.brownModelIndexCohomologyXEquiv`, as an isomorphism
between the objects of the classical complex and of the cellular chain complex. -/
private def chainXIso {q : ℤ} {n : ℕ} (hq : q = n) :
    (indexCohomologyComplex hM (fun _ _ h ↦ brownModel_cocycle_m_eq_zero (H := H) τ hC h) k).X q ≅
      (twistedCellularChainComplex C
        ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).obj L)).X
        n :=
  (brownModelIndexCohomologyXEquiv τ e hq).toModuleIso (g₁ := Finsupp.instAddCommGroup) ≪≫
    eqToIso (twistedCellularChainComplex_X C _ n).symm

variable (H) in
/-- The degreewise identifications commute with the differentials. -/
private theorem chainXIso_comm {q : ℤ} {n : ℕ} (hq : q = n) :
    (indexCohomologyComplex hM (fun _ _ h ↦ brownModel_cocycle_m_eq_zero (H := H) τ hC h) k).d
        (q + 1) q ≫ (chainXIso τ H hC e hq).hom =
      (chainXIso τ H hC e (q := q + 1) (n := n + 1) (by rw [hq, Nat.cast_succ])).hom ≫
        (twistedCellularChainComplex C
          ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).obj
            L)).d (n + 1) n := by
  subst hq
  have h : (indexCohomologyComplex hM (fun _ _ h ↦ brownModel_cocycle_m_eq_zero (H := H) τ hC h)
      k).d (n + 1) n ≫ ((brownModelIndexCohomologyXEquiv τ e rfl).toModuleIso
        (g₁ := Finsupp.instAddCommGroup)).hom =
      ((brownModelIndexCohomologyXEquiv τ e (Nat.cast_succ n).symm).toModuleIso
        (g₁ := Finsupp.instAddCommGroup)).hom ≫ twistedCellularDifferential C _ n := by
    ext c
    exact (congrArg (brownModelIndexCohomologyXEquiv τ e rfl)
      (indexCohomologyComplex_d_hom_apply hM _ k n c)).trans
        (twistedCellularDifferential_brownModelIndexCohomologyXEquiv τ H hC e n c).symm
  change _ ≫ (_ ≫ eqToHom (twistedCellularChainComplex_X C _ n).symm) =
    (_ ≫ eqToHom (twistedCellularChainComplex_X C _ (n + 1)).symm) ≫ _
  rw [twistedCellularChainComplex_d]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc, h]
  exact Category.assoc _ _ _

variable (H) in
/-- In degree zero, the comparison of the short complexes computing the homologies of the
classical complex and of the cellular chain complex: the degreewise identifications in degrees
`1` and `0`, and zero out of the vanishing degree `-1` of the classical complex. -/
private def chainShortComplexHomZero :
    (indexCohomologyComplex hM (fun _ _ h ↦ brownModel_cocycle_m_eq_zero (H := H) τ hC h) k).sc'
        (0 + 1) 0 (-1) ⟶
      (twistedCellularChainComplex C
        ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).obj
          L)).sc' (0 + 1) 0 0 where
  τ₁ := (chainXIso τ H hC e (q := 0 + 1) (n := 0 + 1) rfl).hom
  τ₂ := (chainXIso τ H hC e (q := 0) (n := 0) rfl).hom
  τ₃ := 0
  comm₁₂ := (chainXIso_comm τ H hC e (q := 0) (n := 0) rfl).symm
  comm₂₃ := by
    rw [Limits.comp_zero, HomologicalComplex.shortComplexFunctor'_obj_g,
      HomologicalComplex.shape _ 0 0 (by simp), Limits.comp_zero]

variable (H) in
/-- **The classical complex of Brown's cocycle computes cellular homology with local
coefficients.** For a local system `L` on `X` whose fibre is identified with the cohomology
`H^k(𝓕)` of a differential graded module over the chains on the Moore loops, compatibly with
monodromy, the homology in degree `p` of the classical complex of Brown's cocycle on `H^k(𝓕)` is
the cellular homology of `C` with coefficients in the restriction of `L`. -/
def brownModelIndexCohomologyHomologyIso : (p : ℕ) →
    (indexCohomologyComplex hM (fun _ _ h ↦ brownModel_cocycle_m_eq_zero (H := H) τ hC h)
        k).homology (p : ℤ) ≅
      (twistedCellularChainComplex C
        ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).obj
          L)).homology p
  | 0 =>
    haveI : IsEmpty {x : Σ n, cell C n // (x.1 : ℤ) = -1} := ⟨fun x ↦ by have := x.property; omega⟩
    haveI := ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono'
      (chainShortComplexHomZero τ H hC e)
      (inferInstanceAs (Epi (chainXIso τ H hC e (q := 0 + 1) (n := 0 + 1) rfl).hom))
      (inferInstanceAs (IsIso (chainXIso τ H hC e (q := 0) (n := 0) rfl).hom))
      ((ModuleCat.mono_iff_injective _).2 fun a b _ ↦ Finsupp.ext fun i ↦ isEmptyElim i)
    eqToIso (by rw [Nat.cast_zero]) ≪≫
      HomologicalComplex.homologyIsoSc' _ (0 + 1) 0 (-1) (by simp) (by simp) ≪≫
      asIso (ShortComplex.homologyMap (chainShortComplexHomZero τ H hC e)) ≪≫
      (HomologicalComplex.homologyIsoSc' _ (0 + 1) 0 0 (by simp) (by simp)).symm
  | n + 1 =>
    eqToIso (by rw [Nat.cast_succ]) ≪≫
      HomologicalComplex.homologyIsoSc' _ ((n : ℤ) + 1 + 1) ((n : ℤ) + 1) n (by simp)
        (by simp) ≪≫
      ShortComplex.homologyMapIso (ShortComplex.isoMk
        (chainXIso τ H hC e (q := (n : ℤ) + 1 + 1) (n := n + 1 + 1) (by push_cast; rfl))
        (chainXIso τ H hC e (q := (n : ℤ) + 1) (n := n + 1) (by push_cast; rfl))
        (chainXIso τ H hC e (q := n) (n := n) rfl)
        (chainXIso_comm τ H hC e (q := (n : ℤ) + 1) (n := n + 1) (by push_cast; rfl)).symm
        (chainXIso_comm τ H hC e (q := n) (n := n) rfl).symm) ≪≫
      (HomologicalComplex.homologyIsoSc' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)).symm

variable (H) in
/-- **The `E²` page of the Serre spectral sequence of a map into a CW complex.** Let `C ⊆ X` be a
CW complex containing the path component of `b`, `p : E → X` a map, and `L` a local system on `X`
whose fibre is identified with the cohomology `H^{i + 2j + 1}` of the chains on the fibre `F'_b` of
the Moore-path replacement of `p`, compatibly with monodromy. Then the object at `(i, j)` of the
page `3` of the Serre spectral sequence on cubical chains of `E' → X` (the classical `E₂` page, in
Mathlib's numbering of pages) is the twisted singular homology in degree `n = j + 1` of `C` with
coefficients in the restriction of `L`. -/
def brownModelSerreSecondPageXIsoTwistedHomology {E : Type} [TopologicalSpace E] (p : C(E, X))
    (i j : ℤ) (n : ℕ) (hn : j + 1 = n)
    (e : (L.monodromyRepresentation b).Equiv
      ((cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace X b)
        R).cohomologyGradingRepresentation (i + 2 * j + 1))) :
    ((TopCat.cubicalSerreSpectralSequence C (TopCat.ofHom (endpoint p)) R).page 3).X (i, j) ≅
      (complexBasePair C).twistedHomology
        ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).obj L)
        n :=
  brownModelSerreSecondPageXIso (H := H) τ hC p i j ≪≫ eqToIso (by rw [hn]) ≪≫
    brownModelIndexCohomologyHomologyIso τ H hC e n ≪≫ twistedCellularSingularHomologyIso C _ n

end TauCeti
