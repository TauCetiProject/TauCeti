/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Products
public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Homology
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.TwistedCellularComparison
public import TauCeti.AlgebraicTopology.DGLocalSystem.SecondPage

/-!
# The second page of the Serre spectral sequence as homology with local coefficients

Let `C ⊆ X` be a CW complex containing the path component of `b`, with Brown's model
`TauCeti.brownModel` built from Moore paths `τ` from `b` to the centres of the cells, and let `ℳ` be
a DG local system on `(X, b)`. The classical complex of Brown's cocycle on the cohomology `H^k(ℳ)`
(`TauCeti.RowFiniteTwistingCocycle.indexCohomologyComplex`) has in degree `n` the finitely supported
families indexed by the `n`-cells with values in `H^k(ℳ)`. The cellular chains of `C` with
coefficients in a local system `L` (`TauCeti.twistedCellularChainComplex`) have in degree `n` one
copy of the fibre of `L` over the centre of each `n`-cell (`TauCeti.twistedCellularChainGroupIso`).
When the fibre of `L` at `b` is identified with `H^k(ℳ)` as a representation of the fundamental
group, by an equivalence `e`, the two agree degreewise
(`TauCeti.cellFinsuppIsoTwistedCellularChainGroup`): a value `v` at the `n`-cell `j` goes to
`e⁻¹ v`, transported to the centre of `j` along `τ` (`TauCeti.cellCenterTransport`), and multiplied
by the sign `(-1) ^ (n k + n (n - 1) / 2)`.

The entries of Brown's cocycle are the incidence coefficients of the cellular chains with local
coefficients (`TauCeti.twistedCellularDifferential_twistedCellularChainGroupIso_inv_ι`), and the
differential of the classical complex is `(-1) ^ k` times their action on `H^k(ℳ)`
(`TauCeti.RowFiniteTwistingCocycle.symm_indexCohomologyEntry_apply`). The signs reconcile the two:
out of every cell of dimension at least `2`, the degreewise isomorphisms carry the classical
differential to the cellular differential
(`TauCeti.ofHom_indexCohomologyD_comp_cellFinsuppIsoTwistedCellularChainGroup_hom`). The homology
in a degree `n ≥ 2` only involves the differentials out of the cells of dimensions `n` and `n + 1`,
so the homology of the classical complex in degree `n` is the cellular homology of `C` with
coefficients in `L` (`TauCeti.brownModelTwistedCellularHomologyIso`), and hence the singular
homology `H_n(C; L)`.

For `ℳ` the chains on the fibre `F'_b` of the Moore-path replacement of a map `p : E → X`, the
classical complex computes the second page of the Serre spectral sequence on cubical chains of the
end point map `E' → X` (`TauCeti.brownModelSerreSecondPageXIso`). So for every local system `L` on
`X` whose fibre at `b` is the homology `H_q(F'_b)`, as a representation of the fundamental group,
the second page is `E²_{n,q} ≅ H_n(C; L)` for `n ≥ 2`
(`TauCeti.cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology`). This is the classical
computation of the second page of the Serre spectral sequence with local coefficients, in the
columns `n ≥ 2`.

## Main definitions

* `TauCeti.cellFinsuppIsoTwistedCellularChainGroup`: in degree `n`, the classical complex of
  Brown's cocycle on `H^k(ℳ)` is the cellular chain group `H_n(Xⁿ, Xⁿ⁻¹; L)`.
* `TauCeti.brownModelTwistedCellularHomologyIso`: in degrees `n ≥ 2`, the homology of the
  classical complex is the cellular homology of `C` with coefficients in `L`.
* `TauCeti.cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology`: in the columns `n ≥ 2`,
  the second page of the Serre spectral sequence on cubical chains of `E' → X` is `H_n(C; L)`.

## Main results

* `TauCeti.cellFinsuppIsoTwistedCellularChainGroup_hom_single`: the degreewise isomorphism on the
  family supported at one cell.
* `TauCeti.ofHom_indexCohomologyD_comp_cellFinsuppIsoTwistedCellularChainGroup_hom`: out of the
  cells of dimension at least `2`, the degreewise isomorphisms carry the classical differential to
  the cellular differential.
* `TauCeti.homologyπ_brownModelTwistedCellularHomologyIso_hom_homologyι`: the isomorphism of
  homology is induced by the degreewise isomorphism.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 3 (Theorem 3.3.5) and §7.2
  (Theorem 7.2.1).
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VI (cellular
  chains with local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex MulOpposite

namespace TauCeti

open MooreReplacement

section Cells

variable {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]

/-- The `n`-cells of `C` are the generators of index `q = n` of Brown's model of `C`, whose
generators are all the cells, indexed by their dimension. -/
private def cellEquivIndex (n : ℕ) (q : ℤ) (h : (n : ℤ) = q) :
    cell C n ≃ {x : Σ n, cell C n // (x.1 : ℤ) = q} :=
  (Equiv.sigmaSubtype n).symm.trans (Equiv.subtypeEquivRight fun x ↦ by rw [← h, Nat.cast_inj])

private theorem cellEquivIndex_apply (n : ℕ) (q : ℤ) (h : (n : ℤ) = q) (j : cell C n) :
    cellEquivIndex n q h j = ⟨⟨n, j⟩, h⟩ :=
  (rfl)

end Cells

section Brown

variable {X : TopCat.{0}} [T2Space X] {b : X} {C : Set X} [CWComplex C]
  (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween X b (map n j 0))
  {R : Type} [CommRing R] {L : LocalCoefficientSystem.{0, 0, 0} R X} (H : Type*)
  (hC : pathComponent b ⊆ C)
  {M : Type} [AddCommGroup M] [Module R M] [Module (loopChainAlgebra X b R)ᵐᵒᵖ M]
  [IsScalarTower R (loopChainAlgebra X b R)ᵐᵒᵖ M] {ℳ : ℤ → Submodule R M}
  [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul
    (InternalGrading.ofDecomposition (cubicalChainGrading (MooreLoopSpace X b) R)).opposite.piece ℳ]
  {dM : M →ₗ[R] M} (hM : IsDGRightModule (loopChain_isDGAlgebra X b R) ℳ dM) {k : ℤ}
  (e : (L.monodromyRepresentation b).Equiv (hM.cohomologyGradingRepresentation k))

/-- The sign `(-1) ^ (n k + n (n - 1) / 2)` by which
`TauCeti.cellFinsuppIsoTwistedCellularChainGroup` scales the degree `n`; it reconciles the sign
`(-1) ^ k` of the classical differential on `H^k(ℳ)` with the sign `(-1) ^ n` of the cellular
differential into the `n`-cells. -/
private abbrev chainsSign (n : ℕ) (k : ℤ) : R :=
  negOnePowCast R ((n : ℤ) * k + (n.choose 2 : ℕ))

private theorem chainsSign_succ (n : ℕ) (k : ℤ) :
    chainsSign (R := R) n k * negOnePowCast R k = (-1 : R) ^ n * chainsSign (n + 1) k := by
  rw [← Int.cast_negOnePow_natCast, ← negOnePowCast_eq_intCast, mul_comm (negOnePowCast R n),
    chainsSign, chainsSign, ← negOnePowCast_add, ← negOnePowCast_add]
  exact negOnePowCast_eq_of_even_sub ⟨-n, by
    rw [Nat.choose_succ_succ', Nat.choose_one_right]; push_cast; ring⟩

/-- On the summand of an `n`-cell `j`: a value `v ∈ H^k(ℳ)` goes to the sign of the degree times
`e⁻¹ v ∈ L_b`, transported from `b` to the centre of `j`. -/
private def summandIso (n : ℕ) (j : cell C n) :
    ModuleCat.of R (hM.cohomologyGrading k) ≅ L.obj (FundamentalGroupoid.mk (map n j 0 : X)) :=
  (e.toLinearEquiv.symm.trans ((LinearEquiv.ofInvolutive (chainsSign (R := R) n k • LinearMap.id)
    fun _ ↦ by simp).trans
    (L.mapIso (asIso (cellCenterTransport τ n j))).toLinearEquiv)).toModuleIso

private theorem summandIso_hom_apply (n : ℕ) (j : cell C n) (v : hM.cohomologyGrading k) :
    (summandIso τ hM e n j).hom v =
      L.map (cellCenterTransport τ n j) (chainsSign (R := R) n k • e.symm v) := by
  rw [summandIso, LinearEquiv.toModuleIso_hom, ModuleCat.ofHom_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply, Functor.mapIso_hom,
    asIso_hom]
  -- `LinearEquiv.ofInvolutive f` applies `f`, here the scaling by the sign, and the inverse of the
  -- linear equivalence underlying `e` is `e.symm`, both by definition. Neither `rw` nor `simp` can
  -- use `LinearEquiv.coe_ofInvolutive` here: the involutivity proof in the goal does not have the
  -- type `Function.Involutive` at the transparency at which they check the rewritten goal.
  rfl

/-- The degreewise identification of `TauCeti.cellFinsuppIsoTwistedCellularChainGroup`, as a linear
equivalence: families indexed by the `n`-cells go to the coproduct of copies of `H^k(ℳ)`, each
copy to the fibre over the centre of its cell by `summandIso`, and the coproduct of these fibres
to the cellular chain group. -/
private def chainsEquiv (n : ℕ) (q : ℤ) (h : (n : ℤ) = q) :
    ({x : Σ n, cell C n // (x.1 : ℤ) = q} →₀ hM.cohomologyGrading k) ≃ₗ[R]
      twistedCellularChainGroup.{0, 0, 0} C
        ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).obj L)
        n :=
  (Finsupp.domLCongr (cellEquivIndex n q h).symm).trans
    ((ModuleCat.coprodLinearEquivFinsupp (ModuleCat.of R (hM.cohomologyGrading k))
      (cell C n)).symm.trans ((Sigma.mapIso (summandIso τ hM e n)).toLinearEquiv.trans
        (twistedCellularChainGroupIso C ((LocalCoefficientSystem.pullback (X := TopCat.of C)
          (ContinuousMap.subtypeVal C)).obj L) n).symm.toLinearEquiv))

variable (k) in
/-- **The classical complex of Brown's cocycle is the cellular chain complex, degreewise.** Let
`e` identify the fibre at `b` of a local system `L` on `X` with the cohomology `H^k(ℳ)` of a DG
local system, as representations of the fundamental group. In degree `q = n`, the classical
complex of Brown's cocycle on `H^k(ℳ)`, the finitely supported families indexed by the `n`-cells
with values in `H^k(ℳ)`, is the cellular chain group `H_n(Xⁿ, Xⁿ⁻¹; L|_C)` with coefficients in
the restriction of `L` to `C`. On the family supported at a cell it is
`TauCeti.cellFinsuppIsoTwistedCellularChainGroup_hom_single`. -/
def cellFinsuppIsoTwistedCellularChainGroup (n : ℕ) (q : ℤ) (h : (n : ℤ) = q) :
    ModuleCat.of R ({x : Σ n, cell C n // (x.1 : ℤ) = q} →₀ hM.cohomologyGrading k) ≅
      twistedCellularChainGroup.{0, 0, 0} C
        ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).obj L)
        n :=
  (chainsEquiv τ hM e n q h).toModuleIso

/-- `TauCeti.cellFinsuppIsoTwistedCellularChainGroup` applies `chainsEquiv`. -/
private theorem cellFinsuppIsoTwistedCellularChainGroup_hom_apply (n : ℕ) (q : ℤ)
    (h : (n : ℤ) = q) (x : {x : Σ n, cell C n // (x.1 : ℤ) = q} →₀ hM.cohomologyGrading k) :
    (cellFinsuppIsoTwistedCellularChainGroup τ hM k e n q h).hom x = chainsEquiv τ hM e n q h x :=
  (rfl)

/-- **The degreewise isomorphism on a family supported at one cell**: the value `v ∈ H^k(ℳ)` at the
`n`-cell `j` goes to the coefficient `(-1) ^ (n k + n (n - 1) / 2) e⁻¹ v`, transported to the
centre of `j` along `TauCeti.cellCenterTransport`, in the summand of `j` of the cellular chains. -/
@[simp]
theorem cellFinsuppIsoTwistedCellularChainGroup_hom_single (n : ℕ) (q : ℤ) (h : (n : ℤ) = q)
    (j : cell C n) (v : hM.cohomologyGrading k) :
    (cellFinsuppIsoTwistedCellularChainGroup τ hM k e n q h).hom
        (Finsupp.single ⟨⟨n, j⟩, h⟩ v) =
      (twistedCellularChainGroupIso C ((LocalCoefficientSystem.pullback (X := TopCat.of C)
          (ContinuousMap.subtypeVal C)).obj L) n).inv
        (Sigma.ι (fun j : cell C n ↦ L.obj (FundamentalGroupoid.mk (map n j 0 : X))) j
          (L.map (cellCenterTransport τ n j)
            (negOnePowCast R ((n : ℤ) * k + (n.choose 2 : ℕ)) • e.symm v))) := by
  have hs : (Finsupp.domLCongr (R := R) (M := hM.cohomologyGrading k)
      (cellEquivIndex n q h).symm) (Finsupp.single ⟨⟨n, j⟩, h⟩ v) = Finsupp.single j v := by
    rw [Finsupp.domLCongr_single, ← cellEquivIndex_apply n q h j, Equiv.symm_apply_apply]
  have key : (Sigma.mapIso (summandIso τ hM e n)).hom
      (Sigma.ι (fun _ : cell C n ↦ ModuleCat.of R (hM.cohomologyGrading k)) j v) =
        Sigma.ι (fun j : cell C n ↦ L.obj (FundamentalGroupoid.mk (map n j 0 : X))) j
          (L.map (cellCenterTransport τ n j)
            (negOnePowCast R ((n : ℤ) * k + (n.choose 2 : ℕ)) • e.symm v)) := by
    rw [← ModuleCat.comp_apply, Sigma.ι_mapIso_hom, ModuleCat.comp_apply, summandIso_hom_apply]
  -- The last step of `chainsEquiv` identifies the fibres of the restriction of `L` to `C` with
  -- those of `L`, which agree only up to unfolding the pullback, so it is applied with `exact`
  -- rather than rewritten.
  rw [cellFinsuppIsoTwistedCellularChainGroup_hom_apply, chainsEquiv, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, hs, ModuleCat.coprodLinearEquivFinsupp_symm_single]
  exact congrArg (twistedCellularChainGroupIso C ((LocalCoefficientSystem.pullback
    (X := TopCat.of C) (ContinuousMap.subtypeVal C)).obj L) n).inv.hom key

/-- **Out of the cells of dimension at least `2`, the classical differential is the cellular
differential.** Through the degreewise isomorphisms
`TauCeti.cellFinsuppIsoTwistedCellularChainGroup`, the differential
`TauCeti.RowFiniteTwistingCocycle.indexCohomologyD` of the classical complex of Brown's cocycle on
`H^k(ℳ)`, from degree `m + 2` to degree `m + 1`, is the cellular differential
`H_{m+2}(X^{m+2}, X^{m+1}; L|_C) → H_{m+1}(X^{m+1}, X^m; L|_C)`. -/
@[reassoc]
theorem ofHom_indexCohomologyD_comp_cellFinsuppIsoTwistedCellularChainGroup_hom (m : ℕ) (q : ℤ)
    (h : ((m + 1 : ℕ) : ℤ) = q) :
    ModuleCat.ofHom (RowFiniteTwistingCocycle.indexCohomologyD hM
        (fun _ _ h ↦ brownModel_cocycle_m_eq_zero (H := H) (R := R) τ hC h) k q) ≫
        (cellFinsuppIsoTwistedCellularChainGroup τ hM k e (m + 1) q h).hom =
      (cellFinsuppIsoTwistedCellularChainGroup τ hM k e (m + 1 + 1) (q + 1) (by omega)).hom ≫
        twistedCellularDifferential C
          ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).obj L)
          (m + 1) := by
  have h' : ((m + 1 + 1 : ℕ) : ℤ) = q + 1 := by omega
  refine ModuleCat.hom_ext (Finsupp.lhom_ext fun x v ↦ ?_)
  obtain ⟨x, rfl⟩ := (cellEquivIndex (m + 1 + 1) (q + 1) h').surjective x
  set m' := (brownModel H R τ hC).cocycle
  -- The generators in the row of the `(m + 2)`-cell `x`, as the `(m + 1)`-cells of that row.
  set T := (Finset.preimage (m'.m ⟨m + 1 + 1, x⟩).support (Sigma.mk (m + 1))
    sigma_mk_injective.injOn).map (cellEquivIndex (m + 1) q h).toEmbedding
  have hT : ∀ y ∉ T, m'.m ⟨m + 1 + 1, x⟩ y = 0 := fun y hy ↦ by
    obtain ⟨y, rfl⟩ := (cellEquivIndex (m + 1) q h).surjective y
    by_contra hne
    exact hy (Finset.mem_map_of_mem _ (Finset.mem_preimage.2 (Finsupp.mem_support_iff.2 hne)))
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    ModuleCat.hom_ofHom, cellEquivIndex_apply, cellFinsuppIsoTwistedCellularChainGroup_hom_single,
    twistedCellularDifferential_twistedCellularChainGroupIso_inv_ι (H := H) τ hC (m + 1) x,
    RowFiniteTwistingCocycle.indexCohomologyD_single_eq_sum hM _ k q _ T hT, map_sum,
    Finset.sum_map, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Equiv.coe_toEmbedding, cellEquivIndex_apply,
    cellFinsuppIsoTwistedCellularChainGroup_hom_single,
    RowFiniteTwistingCocycle.symm_indexCohomologyEntry_apply hM _ e,
    negOnePow_smul_eq_negOnePowCast_smul (R := R) k, op_smul_eq_classicalAction]
  simp only [map_smul, smul_smul]
  rw [chainsSign_succ, ← smul_smul]
  -- The fibres of the restriction of `L` to `C` are those of `L` only up to unfolding the pullback,
  -- so the linearity of the last map is applied with `exact` rather than rewritten.
  exact map_smul (twistedCellularChainGroupIso C ((LocalCoefficientSystem.pullback
    (X := TopCat.of C) (ContinuousMap.subtypeVal C)).obj L) (m + 1)).inv.hom _ _

/-- `TauCeti.cellFinsuppIsoTwistedCellularChainGroup` between the terms of the two complexes. -/
private def chainsIsoX (n : ℕ) (q : ℤ) (h : (n : ℤ) = q) :
    (RowFiniteTwistingCocycle.indexCohomologyComplex hM
        (fun _ _ h ↦ brownModel_cocycle_m_eq_zero (H := H) (R := R) τ hC h) k).X q ≅
      (twistedCellularChainComplex C ((LocalCoefficientSystem.pullback (X := TopCat.of C)
        (ContinuousMap.subtypeVal C)).obj L)).X n :=
  eqToIso (RowFiniteTwistingCocycle.indexCohomologyComplex_X hM _ k q) ≪≫
    cellFinsuppIsoTwistedCellularChainGroup τ hM k e n q h ≪≫
      eqToIso (twistedCellularChainComplex_X C _ n).symm

/-- The square of `TauCeti.ofHom_indexCohomologyD_comp_cellFinsuppIsoTwistedCellularChainGroup_hom`,
read on the differentials of the two complexes. -/
private theorem chainsIsoX_hom_comp_d (m : ℕ) (p : ℤ) (h : ((m + 1 : ℕ) : ℤ) = p) :
    (chainsIsoX τ H hC hM e (m + 1 + 1) (p + 1) (by omega)).hom ≫
        (twistedCellularChainComplex C ((LocalCoefficientSystem.pullback (X := TopCat.of C)
          (ContinuousMap.subtypeVal C)).obj L)).d (m + 1 + 1) (m + 1) =
      (RowFiniteTwistingCocycle.indexCohomologyComplex hM
          (fun _ _ h ↦ brownModel_cocycle_m_eq_zero (H := H) (R := R) τ hC h) k).d (p + 1) p ≫
        (chainsIsoX τ H hC hM e (m + 1) p h).hom := by
  rw [twistedCellularChainComplex_d]
  simp only [chainsIsoX, Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  rw [← ofHom_indexCohomologyD_comp_cellFinsuppIsoTwistedCellularChainGroup_hom_assoc τ H hC hM e m
    p h, RowFiniteTwistingCocycle.indexCohomologyComplex_d]
  -- The terms of the classical complex are the modules of families by definition
  -- (`RowFiniteTwistingCocycle.indexCohomologyComplex_X`), so the remaining transports are
  -- identities.
  rfl

variable (k) in
/-- **In degrees `n ≥ 2`, the homology of the classical complex of Brown's cocycle is cellular
homology with local coefficients.** Let `e` identify the fibre at `b` of a local system `L` on `X`
with the cohomology `H^k(ℳ)` of a DG local system, as representations of the fundamental group.
In degree `n = m + 2`, the homology of the classical complex of Brown's cocycle on `H^k(ℳ)` is the
cellular homology of `C` with coefficients in the restriction of `L` to `C`. It is induced by the
degreewise isomorphisms `TauCeti.cellFinsuppIsoTwistedCellularChainGroup` in the degrees `n + 1`,
`n` and `n - 1`, between which the differentials leave cells of dimension at least `2`. -/
def brownModelTwistedCellularHomologyIso (m : ℕ) (p : ℤ) (h : ((m + 1 : ℕ) : ℤ) = p) :
    (RowFiniteTwistingCocycle.indexCohomologyComplex hM
        (fun _ _ h ↦ brownModel_cocycle_m_eq_zero (H := H) (R := R) τ hC h) k).homology (p + 1) ≅
      (twistedCellularChainComplex C ((LocalCoefficientSystem.pullback (X := TopCat.of C)
        (ContinuousMap.subtypeVal C)).obj L)).homology (m + 1 + 1) :=
  HomologicalComplex.homologyIsoSc' _ (p + 1 + 1) (p + 1) p (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (ShortComplex.isoMk
      (chainsIsoX τ H hC hM e (m + 1 + 1 + 1) (p + 1 + 1) (by omega))
      (chainsIsoX τ H hC hM e (m + 1 + 1) (p + 1) (by omega))
      (chainsIsoX τ H hC hM e (m + 1) p h)
      (chainsIsoX_hom_comp_d τ H hC hM e (m + 1) (p + 1) (by omega))
      (chainsIsoX_hom_comp_d τ H hC hM e m p h)) ≪≫
    (HomologicalComplex.homologyIsoSc' _ (m + 1 + 1 + 1) (m + 1 + 1) (m + 1) (by simp)
      (by simp)).symm

/-- **`TauCeti.brownModelTwistedCellularHomologyIso` is induced by the degreewise isomorphism.**
The homology class of a cycle of the classical complex in degree `n = m + 2` goes to the homology
class of its image under `TauCeti.cellFinsuppIsoTwistedCellularChainGroup`, read through the
inclusion of the cycles and the projection to the opcycles. -/
theorem homologyπ_brownModelTwistedCellularHomologyIso_hom_homologyι (m : ℕ) (p : ℤ)
    (h : ((m + 1 : ℕ) : ℤ) = p) :
    (RowFiniteTwistingCocycle.indexCohomologyComplex hM
        (fun _ _ h ↦ brownModel_cocycle_m_eq_zero (H := H) (R := R) τ hC h) k).homologyπ (p + 1) ≫
        (brownModelTwistedCellularHomologyIso τ H hC hM k e m p h).hom ≫
        (twistedCellularChainComplex C ((LocalCoefficientSystem.pullback (X := TopCat.of C)
          (ContinuousMap.subtypeVal C)).obj L)).homologyι (m + 1 + 1) =
      (RowFiniteTwistingCocycle.indexCohomologyComplex hM
          (fun _ _ h ↦ brownModel_cocycle_m_eq_zero (H := H) (R := R) τ hC h) k).iCycles (p + 1) ≫
        eqToHom (RowFiniteTwistingCocycle.indexCohomologyComplex_X hM _ k (p + 1)) ≫
        (cellFinsuppIsoTwistedCellularChainGroup τ hM k e (m + 1 + 1) (p + 1) (by omega)).hom ≫
        eqToHom (twistedCellularChainComplex_X C _ (m + 1 + 1)).symm ≫
        (twistedCellularChainComplex C ((LocalCoefficientSystem.pullback (X := TopCat.of C)
          (ContinuousMap.subtypeVal C)).obj L)).pOpcycles (m + 1 + 1) := by
  simp [brownModelTwistedCellularHomologyIso, chainsIsoX]

end Brown

section Serre

variable {E : Type} [TopologicalSpace E] {B : Type} [TopologicalSpace B] [T2Space B] {b : B}
  {C : Set B} [CWComplex C] (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween B b (map n j 0))
  {R : Type} [CommRing R] (hC : pathComponent b ⊆ C) (p : C(E, B))
  {L : LocalCoefficientSystem.{0, 0, 0} R (TopCat.of B)}

/-- **The second page of the Serre spectral sequence is homology with local coefficients, in the
columns `n ≥ 2`.** Let `C ⊆ B` be a CW complex containing the path component of `b` and
`p : E → B` a map, and let `L` be a local system on `B` whose fibre at `b` is identified, by `e`,
with the homology `H_q(F'_b)` of the fibre of the Moore-path replacement of `p`, as
representations of the fundamental group. Then the object at `(i, j)` of the second page (Mathlib's
page `3`) of the Serre spectral sequence on cubical chains of the end point map `E' → B`, in the
classical position `E²_{n,q}` with `n = j + 1 = m + 2` and `-q = i + 2j + 1`, is the singular
homology `H_n(C; L|_C)` of `C` with coefficients in the restriction of `L`. -/
def cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology (i j : ℤ) (m : ℕ)
    (hj : ((m + 1 : ℕ) : ℤ) = j)
    (e : (L.monodromyRepresentation b).Equiv
      ((cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b)
        R).cohomologyGradingRepresentation (i + 2 * j + 1))) :
    ((TopCat.cubicalSerreSpectralSequence C (TopCat.ofHom (endpoint p)) R).page 3).X (i, j) ≅
      (complexBasePair C).twistedHomology
        ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).obj L)
        (m + 1 + 1) :=
  brownModelSerreSecondPageXIso (H := PUnit.{1}) τ hC p i j ≪≫
    brownModelTwistedCellularHomologyIso (X := TopCat.of B) τ PUnit.{1} hC _ (i + 2 * j + 1) e m j
      hj ≪≫
    twistedCellularSingularHomologyIso C _ (m + 1 + 1)

/-- `TauCeti.cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology` is the composite of the
identification `TauCeti.brownModelSerreSecondPageXIso` of the second page with the homology of the
classical complex of Brown's cocycle, `TauCeti.brownModelTwistedCellularHomologyIso`, and the
comparison `TauCeti.twistedCellularSingularHomologyIso` of cellular with singular homology. -/
theorem cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology_eq (i j : ℤ) (m : ℕ)
    (hj : ((m + 1 : ℕ) : ℤ) = j)
    (e : (L.monodromyRepresentation b).Equiv
      ((cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b)
        R).cohomologyGradingRepresentation (i + 2 * j + 1))) :
    cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology τ hC p i j m hj e =
      brownModelSerreSecondPageXIso (H := PUnit.{1}) τ hC p i j ≪≫
        brownModelTwistedCellularHomologyIso (X := TopCat.of B) τ PUnit.{1} hC _ (i + 2 * j + 1)
          e m j hj ≪≫
        twistedCellularSingularHomologyIso C _ (m + 1 + 1) :=
  (rfl)

end Serre

end TauCeti
