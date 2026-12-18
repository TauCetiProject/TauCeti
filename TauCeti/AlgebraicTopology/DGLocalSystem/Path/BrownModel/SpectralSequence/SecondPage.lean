/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import TauCeti.Algebra.Category.ModuleCat.Products
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.SpectralSequence.Coefficients
public import TauCeti.Algebra.Homology.Embedding.DownNatDownInt
public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Homology
public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Naturality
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
out of the cells of every positive dimension, the `1`-cells included, the degreewise isomorphisms
carry the classical differential to the cellular differential
(`TauCeti.ofHom_indexCohomologyD_comp_cellFinsuppIsoTwistedCellularChainGroup_hom`). The classical
complex is indexed by the integers and vanishes in negative degrees, where there are no cells, so
it is the cellular chain complex extended by zero along `ComplexShape.embeddingDownNatDownInt`
(`TauCeti.brownModelIndexCohomologyComplexIso`). Hence in every degree `n ≥ 0` the homology of the
classical complex is the cellular homology of `C` with coefficients in `L`
(`TauCeti.brownModelTwistedCellularHomologyIso`), and so the singular homology `H_n(C; L)`.

These identifications are natural in the coefficients. Let `f : ℳ → 𝒩` be a morphism of DG local
systems and `η : L ⟶ L'` a morphism of local systems that intertwines the identifications `e` and
`e'` of the fibres at `b` with `H^k(ℳ)` and `H^k(𝒩)` and the map `H^k(f)`. Then the
identification of classical with cellular complexes carries the morphism of classical complexes of
`f` (`TauCeti.RowFiniteTwistingCocycle.indexCohomologyComplexMap`) to the morphism of cellular
chain complexes of `η` (`TauCeti.brownModelIndexCohomologyComplexIso_hom_naturality`), and so on
homology (`TauCeti.brownModelTwistedCellularHomologyIso_hom_naturality`). On the summand of a cell,
this is the naturality of the transport to its centre and of the decomposition of the cellular
chain group into fibres (`TauCeti.twistedCellularChainGroupIso_inv_naturality_coefficient`).

For `ℳ` the chains on the fibre `F'_b` of the Moore-path replacement of a map `p : E → X`, the
classical complex computes the second page of the Serre spectral sequence on cubical chains of the
end point map `E' → X` (`TauCeti.brownModelSerreSecondPageXIso`). So for every local system `L` on
`X` whose fibre at `b` is the homology `H_q(F'_b)`, as a representation of the fundamental group,
the second page is `E²_{n,q} ≅ H_n(C; L)` in every column `n ≥ 0`
(`TauCeti.cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology`). This is the classical
computation of the second page of the Serre spectral sequence with local coefficients.

## Main definitions

* `TauCeti.cellFinsuppIsoTwistedCellularChainGroup`: in degree `n`, the classical complex of
  Brown's cocycle on `H^k(ℳ)` is the cellular chain group `H_n(Xⁿ, Xⁿ⁻¹; L)`.
* `TauCeti.brownModelIndexCohomologyComplexIso`: the classical complex of Brown's cocycle is the
  cellular chain complex of `C` with coefficients in `L`, extended by zero to the integers.
* `TauCeti.brownModelTwistedCellularHomologyIso`: in every degree `n ≥ 0`, the homology of the
  classical complex is the cellular homology of `C` with coefficients in `L`.
* `TauCeti.cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology`: in every column `n ≥ 0`,
  the second page of the Serre spectral sequence on cubical chains of `E' → X` is `H_n(C; L)`.

## Main results

* The classical complex of Brown's cocycle is strictly supported along
  `ComplexShape.embeddingDownNatDownInt`: it vanishes in negative degrees.
* `TauCeti.cellFinsuppIsoTwistedCellularChainGroup_hom_single`: the degreewise isomorphism on the
  family supported at one cell.
* `TauCeti.ofHom_indexCohomologyD_comp_cellFinsuppIsoTwistedCellularChainGroup_hom`: the degreewise
  isomorphisms carry the classical differential to the cellular differential.
* `TauCeti.brownModelIndexCohomologyComplexIso_hom_f`: in degree `n ≥ 0`, the isomorphism of
  complexes is the degreewise isomorphism.
* `TauCeti.homologyπ_brownModelTwistedCellularHomologyIso_hom_homologyι`: the isomorphism of
  homology is induced by the degreewise isomorphism.
* `TauCeti.brownModelIndexCohomologyComplexIso_hom_naturality`,
  `TauCeti.brownModelTwistedCellularHomologyIso_hom_naturality`: the identifications are natural
  in the coefficients.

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

/-- **The classical differential is the cellular differential.** Through the degreewise
isomorphisms `TauCeti.cellFinsuppIsoTwistedCellularChainGroup`, the differential
`TauCeti.RowFiniteTwistingCocycle.indexCohomologyD` of the classical complex of Brown's cocycle on
`H^k(ℳ)`, from degree `m + 1` to degree `m`, is the cellular differential
`H_{m+1}(X^{m+1}, X^m; L|_C) → H_m(X^m, X^{m-1}; L|_C)`, out of the cells of every positive
dimension, the `1`-cells included. -/
@[reassoc]
theorem ofHom_indexCohomologyD_comp_cellFinsuppIsoTwistedCellularChainGroup_hom (m : ℕ) (q : ℤ)
    (h : (m : ℤ) = q) :
    ModuleCat.ofHom (RowFiniteTwistingCocycle.indexCohomologyD hM
        (fun _ _ h ↦ (brownModel H R τ hC).cocycle_m_eq_zero_of_le h) k q) ≫
        (cellFinsuppIsoTwistedCellularChainGroup τ hM k e m q h).hom =
      (cellFinsuppIsoTwistedCellularChainGroup τ hM k e (m + 1) (q + 1) (by omega)).hom ≫
        twistedCellularDifferential C
          ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).obj L)
          m := by
  have h' : ((m + 1 : ℕ) : ℤ) = q + 1 := by omega
  refine ModuleCat.hom_ext (Finsupp.lhom_ext fun x v ↦ ?_)
  obtain ⟨x, rfl⟩ := (cellEquivIndex (m + 1) (q + 1) h').surjective x
  set m' := (brownModel H R τ hC).cocycle
  -- The generators in the row of the `(m + 1)`-cell `x`, as the `m`-cells of that row.
  set T := (Finset.preimage (m'.m ⟨m + 1, x⟩).support (Sigma.mk m)
    sigma_mk_injective.injOn).map (cellEquivIndex m q h).toEmbedding
  have hT : ∀ y ∉ T, m'.m ⟨m + 1, x⟩ y = 0 := fun y hy ↦ by
    obtain ⟨y, rfl⟩ := (cellEquivIndex m q h).surjective y
    by_contra hne
    exact hy (Finset.mem_map_of_mem _ (Finset.mem_preimage.2 (Finsupp.mem_support_iff.2 hne)))
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    ModuleCat.hom_ofHom, cellEquivIndex_apply, cellFinsuppIsoTwistedCellularChainGroup_hom_single,
    twistedCellularDifferential_twistedCellularChainGroupIso_inv_ι (H := H) τ hC m x,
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
    (X := TopCat.of C) (ContinuousMap.subtypeVal C)).obj L) m).inv.hom _ _

/-- `TauCeti.cellFinsuppIsoTwistedCellularChainGroup` between the terms of the two complexes. -/
private def chainsIsoX (n : ℕ) (q : ℤ) (h : (n : ℤ) = q) :
    (RowFiniteTwistingCocycle.indexCohomologyComplex hM
        (fun _ _ h ↦ (brownModel H R τ hC).cocycle_m_eq_zero_of_le h) k).X q ≅
      (twistedCellularChainComplex C ((LocalCoefficientSystem.pullback (X := TopCat.of C)
        (ContinuousMap.subtypeVal C)).obj L)).X n :=
  eqToIso (RowFiniteTwistingCocycle.indexCohomologyComplex_X hM _ k q) ≪≫
    cellFinsuppIsoTwistedCellularChainGroup τ hM k e n q h ≪≫
      eqToIso (twistedCellularChainComplex_X C _ n).symm

/-- The square of `TauCeti.ofHom_indexCohomologyD_comp_cellFinsuppIsoTwistedCellularChainGroup_hom`,
read on the differentials of the two complexes. -/
@[reassoc]
private theorem chainsIsoX_hom_comp_d (m : ℕ) (p : ℤ) (h : (m : ℤ) = p) :
    (chainsIsoX τ H hC hM e (m + 1) (p + 1) (by omega)).hom ≫
        (twistedCellularChainComplex C ((LocalCoefficientSystem.pullback (X := TopCat.of C)
          (ContinuousMap.subtypeVal C)).obj L)).d (m + 1) m =
      (RowFiniteTwistingCocycle.indexCohomologyComplex hM
          (fun _ _ h ↦ (brownModel H R τ hC).cocycle_m_eq_zero_of_le h) k).d (p + 1) p ≫
        (chainsIsoX τ H hC hM e m p h).hom := by
  rw [twistedCellularChainComplex_d]
  simp only [chainsIsoX, Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  rw [← ofHom_indexCohomologyD_comp_cellFinsuppIsoTwistedCellularChainGroup_hom_assoc τ H hC hM e m
    p h, RowFiniteTwistingCocycle.indexCohomologyComplex_d]
  -- The terms of the classical complex are the modules of families by definition
  -- (`RowFiniteTwistingCocycle.indexCohomologyComplex_X`), so the remaining transports are
  -- identities.
  rfl

/-- The classical complex of Brown's cocycle is strictly supported in nonnegative degrees: there
are no cells of negative dimension. -/
instance : (RowFiniteTwistingCocycle.indexCohomologyComplex hM
    (fun _ _ h ↦ (brownModel H R τ hC).cocycle_m_eq_zero_of_le h) k).IsStrictlySupported
      ComplexShape.embeddingDownNatDownInt where
  isZero q hq := by
    have : IsEmpty {x : Σ n, cell C n // (x.1 : ℤ) = q} := ⟨fun x ↦ hq x.val.fst x.property⟩
    rw [RowFiniteTwistingCocycle.indexCohomologyComplex_X]
    exact ModuleCat.isZero_of_subsingleton _

variable (k) in
/-- **The classical complex of Brown's cocycle is the cellular chain complex.** Let `e` identify
the fibre at `b` of a local system `L` on `X` with the cohomology `H^k(ℳ)` of a DG local system, as
representations of the fundamental group. The classical complex of Brown's cocycle on `H^k(ℳ)`,
indexed by the integers, is the cellular chain complex of `C` with coefficients in the restriction
of `L` to `C`, extended by zero to the integers along `ComplexShape.embeddingDownNatDownInt`. As
the classical complex vanishes in negative degrees, `HomologicalComplex.πStupidTrunc` identifies it
with the extension by zero of its restriction to `ℕ`, which the degreewise isomorphisms
`TauCeti.cellFinsuppIsoTwistedCellularChainGroup` identify with the cellular chain complex
(`TauCeti.brownModelIndexCohomologyComplexIso_hom_f`). -/
def brownModelIndexCohomologyComplexIso :
    RowFiniteTwistingCocycle.indexCohomologyComplex hM
        (fun _ _ h ↦ (brownModel H R τ hC).cocycle_m_eq_zero_of_le h) k ≅
      (twistedCellularChainComplex C ((LocalCoefficientSystem.pullback (X := TopCat.of C)
        (ContinuousMap.subtypeVal C)).obj L)).extend ComplexShape.embeddingDownNatDownInt :=
  asIso (HomologicalComplex.πStupidTrunc _ ComplexShape.embeddingDownNatDownInt) ≪≫
    (ComplexShape.embeddingDownNatDownInt.extendFunctor _).mapIso
      (HomologicalComplex.Hom.isoOfComponents (fun n ↦ chainsIsoX τ H hC hM e n n rfl)
        fun i j hij ↦ by
          obtain rfl : j + 1 = i := hij
          exact chainsIsoX_hom_comp_d τ H hC hM e j j rfl)

/-- **`TauCeti.brownModelIndexCohomologyComplexIso` in degree `n ≥ 0`** is the degreewise
isomorphism `TauCeti.cellFinsuppIsoTwistedCellularChainGroup`, followed by the identification of
the extended complex with the cellular chain complex in degree `n`. -/
theorem brownModelIndexCohomologyComplexIso_hom_f (n : ℕ) (q : ℤ) (h : (n : ℤ) = q) :
    (brownModelIndexCohomologyComplexIso τ H hC hM k e).hom.f q =
      eqToHom (RowFiniteTwistingCocycle.indexCohomologyComplex_X hM _ k q) ≫
        (cellFinsuppIsoTwistedCellularChainGroup τ hM k e n q h).hom ≫
        eqToHom (twistedCellularChainComplex_X C _ n).symm ≫
        (HomologicalComplex.extendXIso _ ComplexShape.embeddingDownNatDownInt h).inv := by
  subst h
  simp [brownModelIndexCohomologyComplexIso, HomologicalComplex.πStupidTrunc_f,
    HomologicalComplex.πStupidTruncf_eq' _ _ (ComplexShape.embeddingDownNatDownInt_f n),
    HomologicalComplex.extendMap_f _ _ (ComplexShape.embeddingDownNatDownInt_f n),
    HomologicalComplex.restrictionXIso, chainsIsoX]
  -- The remaining component of `HomologicalComplex.Hom.isoOfComponents` is `chainsIsoX` by
  -- definition, but its source is the restriction of the classical complex as unfolded from the
  -- stupid truncation, so `HomologicalComplex.Hom.isoOfComponents_hom_f` does not match it
  -- syntactically.
  rfl

variable (k) in
/-- **The homology of the classical complex of Brown's cocycle is cellular homology with local
coefficients.** Let `e` identify the fibre at `b` of a local system `L` on `X` with the cohomology
`H^k(ℳ)` of a DG local system, as representations of the fundamental group. In every degree
`n ≥ 0`, the homology of the classical complex of Brown's cocycle on `H^k(ℳ)` is the cellular
homology of `C` with coefficients in the restriction of `L` to `C`. It is induced by the
degreewise isomorphism `TauCeti.cellFinsuppIsoTwistedCellularChainGroup`
(`TauCeti.homologyπ_brownModelTwistedCellularHomologyIso_hom_homologyι`). -/
def brownModelTwistedCellularHomologyIso (n : ℕ) (p : ℤ) (h : (n : ℤ) = p) :
    (RowFiniteTwistingCocycle.indexCohomologyComplex hM
        (fun _ _ h ↦ (brownModel H R τ hC).cocycle_m_eq_zero_of_le h) k).homology p ≅
      (twistedCellularChainComplex C ((LocalCoefficientSystem.pullback (X := TopCat.of C)
        (ContinuousMap.subtypeVal C)).obj L)).homology n :=
  HomologicalComplex.homologyMapIso (brownModelIndexCohomologyComplexIso τ H hC hM k e) p ≪≫
    HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingDownNatDownInt
      ((ComplexShape.embeddingDownNatDownInt_f n).trans h)

/-- **`TauCeti.brownModelTwistedCellularHomologyIso` is induced by the degreewise isomorphism.**
The homology class of a cycle of the classical complex in degree `n` goes to the homology class of
its image under `TauCeti.cellFinsuppIsoTwistedCellularChainGroup`, read through the inclusion of
the cycles and the projection to the opcycles. -/
theorem homologyπ_brownModelTwistedCellularHomologyIso_hom_homologyι (n : ℕ) (p : ℤ)
    (h : (n : ℤ) = p) :
    (RowFiniteTwistingCocycle.indexCohomologyComplex hM
        (fun _ _ h ↦ (brownModel H R τ hC).cocycle_m_eq_zero_of_le h) k).homologyπ p ≫
        (brownModelTwistedCellularHomologyIso τ H hC hM k e n p h).hom ≫
        (twistedCellularChainComplex C ((LocalCoefficientSystem.pullback (X := TopCat.of C)
          (ContinuousMap.subtypeVal C)).obj L)).homologyι n =
      (RowFiniteTwistingCocycle.indexCohomologyComplex hM
          (fun _ _ h ↦ (brownModel H R τ hC).cocycle_m_eq_zero_of_le h) k).iCycles p ≫
        eqToHom (RowFiniteTwistingCocycle.indexCohomologyComplex_X hM _ k p) ≫
        (cellFinsuppIsoTwistedCellularChainGroup τ hM k e n p h).hom ≫
        eqToHom (twistedCellularChainComplex_X C _ n).symm ≫
        (twistedCellularChainComplex C ((LocalCoefficientSystem.pullback (X := TopCat.of C)
          (ContinuousMap.subtypeVal C)).obj L)).pOpcycles n := by
  simp [brownModelTwistedCellularHomologyIso,
    brownModelIndexCohomologyComplexIso_hom_f τ H hC hM e n p h]

section Naturality

variable {L' : LocalCoefficientSystem.{0, 0, 0} R X}
  {N : Type} [AddCommGroup N] [Module R N] [Module (loopChainAlgebra X b R)ᵐᵒᵖ N]
  [IsScalarTower R (loopChainAlgebra X b R)ᵐᵒᵖ N] {𝒩 : ℤ → Submodule R N}
  [DirectSum.Decomposition 𝒩]
  [SetLike.GradedSMul
    (InternalGrading.ofDecomposition (cubicalChainGrading (MooreLoopSpace X b) R)).opposite.piece 𝒩]
  {dN : N →ₗ[R] N} {hN : IsDGRightModule (loopChain_isDGAlgebra X b R) 𝒩 dN}
  (e' : (L'.monodromyRepresentation b).Equiv (hN.cohomologyGradingRepresentation k))
  (f : DGRightModuleHom hM hN) (η : L ⟶ L')

/-- The degreewise isomorphism `chainsIsoX` is natural in the coefficients: when `η : L ⟶ L'`
intertwines the identifications `e` and `e'` of the fibres at `b` with the map induced by `f` on
`H^k`, applying `H^k(f)` to every value of a family and then identifying with the cellular chains
of `L'` is identifying with the cellular chains of `L` and then applying `η`. -/
private theorem chainsIsoX_hom_naturality
    (hη : ∀ x, e' (η.app (FundamentalGroupoid.mk b) x) = f.cohomologyGradingMap k (e x))
    (n : ℕ) (q : ℤ) (h : (n : ℤ) = q) :
    ((brownModel H R τ hC).cocycle.indexCohomologyComplexMap hM hN
        (fun _ _ h ↦ (brownModel H R τ hC).cocycle_m_eq_zero_of_le h) k f).f q ≫
        (chainsIsoX τ H hC hN e' n q h).hom =
      (chainsIsoX τ H hC hM e n q h).hom ≫
        (twistedCellularChainComplexCoefficientMap C
          ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).map
            η)).f n := by
  have hv (v : hM.cohomologyGrading k) :
      η.app (FundamentalGroupoid.mk b) (e.symm v) = e'.symm (f.cohomologyGradingMap k v) := by
    have := hη (e.symm v)
    rw [Representation.Equiv.apply_symm_apply] at this
    rw [← this, Representation.Equiv.symm_apply_apply]
  simp only [RowFiniteTwistingCocycle.indexCohomologyComplexMap_f,
    twistedCellularChainComplexCoefficientMap_f, chainsIsoX, Iso.trans_hom, eqToIso.hom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  refine ModuleCat.hom_ext (Finsupp.lhom_ext fun x v ↦ ?_)
  obtain ⟨x, rfl⟩ := (cellEquivIndex n q h).surjective x
  simp only [ModuleCat.hom_comp]
  refine congrArg (eqToHom (twistedCellularChainComplex_X C _ n).symm).hom ?_
  -- The terms of the classical complexes are the modules of families by definition
  -- (`TauCeti.RowFiniteTwistingCocycle.indexCohomologyComplex_X`), so their transports are
  -- identities.
  change (cellFinsuppIsoTwistedCellularChainGroup τ hN k e' n q h).hom
      (Finsupp.mapRange.linearMap (f.cohomologyGradingMap k) (Finsupp.single ⟨⟨n, x⟩, h⟩ v)) =
    twistedCellularChainGroupCoefficientMap C
      ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).map η) n
      ((cellFinsuppIsoTwistedCellularChainGroup τ hM k e n q h).hom (Finsupp.single ⟨⟨n, x⟩, h⟩ v))
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
    cellFinsuppIsoTwistedCellularChainGroup_hom_single,
    cellFinsuppIsoTwistedCellularChainGroup_hom_single, ← hv, ← map_smul,
    ← NatTrans.naturality_apply]
  have key := ConcreteCategory.congr_hom (twistedCellularChainGroupIso_inv_naturality_coefficient C
    ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).map η) n)
    (Sigma.ι (fun j : cell C n ↦ L.obj (FundamentalGroupoid.mk (map n j 0 : X))) x
      (L.map (cellCenterTransport τ n x)
        (negOnePowCast R ((n : ℤ) * k + (n.choose 2 : ℕ)) • e.symm v)))
  -- The summands of the coproducts are the fibres of the restrictions of `L` and `L'` to `C` only
  -- up to unfolding the pullback, so the square on the summand of `x` is applied with `exact`.
  refine Eq.trans ?_ (key.trans rfl)
  exact congrArg (twistedCellularChainGroupIso C _ n).inv.hom
    (ConcreteCategory.congr_hom (Sigma.ι_map (fun j : cell C n ↦
      ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).map η).app
        (FundamentalGroupoid.mk
          ⟨map n j 0, openCell_subset_complex n j (map_zero_mem_openCell n j)⟩)) x)
      (L.map (cellCenterTransport τ n x)
        (negOnePowCast R ((n : ℤ) * k + (n.choose 2 : ℕ)) • e.symm v))).symm

variable (k) in
/-- **`TauCeti.brownModelIndexCohomologyComplexIso` is natural in the coefficients.** Let
`f : ℳ → 𝒩` be a morphism of DG local systems and `η : L ⟶ L'` a morphism of local systems on `X`
that intertwines the identifications `e` and `e'` of the fibres at `b` with `H^k(ℳ)` and `H^k(𝒩)`
and the map `H^k(f)` induced by `f`. Then the identifications of the classical complexes of
Brown's cocycle on `H^k(ℳ)` and on `H^k(𝒩)` with the cellular chain complexes of `C` carry the
morphism of classical complexes induced by `f`, which applies `H^k(f)` to every value of a family,
to the morphism of cellular chain complexes induced by the restriction of `η` to `C`, extended by
zero to the integers. -/
@[reassoc]
theorem brownModelIndexCohomologyComplexIso_hom_naturality
    (hη : ∀ x, e' (η.app (FundamentalGroupoid.mk b) x) = f.cohomologyGradingMap k (e x)) :
    (brownModel H R τ hC).cocycle.indexCohomologyComplexMap hM hN
        (fun _ _ h ↦ (brownModel H R τ hC).cocycle_m_eq_zero_of_le h) k f ≫
        (brownModelIndexCohomologyComplexIso τ H hC hN k e').hom =
      (brownModelIndexCohomologyComplexIso τ H hC hM k e).hom ≫
        HomologicalComplex.extendMap (twistedCellularChainComplexCoefficientMap C
          ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).map
            η)) ComplexShape.embeddingDownNatDownInt := by
  ext q : 1
  rcases lt_or_ge q 0 with hq | hq
  · exact (HomologicalComplex.isZero_extend_X _ _ q fun i hi ↦ by
      rw [ComplexShape.embeddingDownNatDownInt_f] at hi; omega).eq_of_tgt _ _
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hq
  have key := chainsIsoX_hom_naturality τ H hC hM e e' f η hη n n rfl
  simp only [chainsIsoX, Iso.trans_hom, eqToIso.hom, Category.assoc] at key
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    brownModelIndexCohomologyComplexIso_hom_f τ H hC hN e' n n rfl,
    brownModelIndexCohomologyComplexIso_hom_f τ H hC hM e n n rfl,
    HomologicalComplex.extendMap_f _ _ (ComplexShape.embeddingDownNatDownInt_f n)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% key]

variable (k) in
/-- **`TauCeti.brownModelTwistedCellularHomologyIso` is natural in the coefficients.** Let
`f : ℳ → 𝒩` be a morphism of DG local systems and `η : L ⟶ L'` a morphism of local systems on `X`
that intertwines the identifications `e` and `e'` of the fibres at `b` with `H^k(ℳ)` and `H^k(𝒩)`
and the map `H^k(f)` induced by `f`. Then, in every degree `n ≥ 0`, the identifications of the
homology of the classical complexes of Brown's cocycle on `H^k(ℳ)` and on `H^k(𝒩)` with the
cellular homology of `C` carry the map induced on homology by `f` to the map induced on cellular
homology by the restriction of `η` to `C`. -/
@[reassoc]
theorem brownModelTwistedCellularHomologyIso_hom_naturality
    (hη : ∀ x, e' (η.app (FundamentalGroupoid.mk b) x) = f.cohomologyGradingMap k (e x))
    (n : ℕ) (p : ℤ) (h : (n : ℤ) = p) :
    HomologicalComplex.homologyMap ((brownModel H R τ hC).cocycle.indexCohomologyComplexMap hM hN
        (fun _ _ h ↦ (brownModel H R τ hC).cocycle_m_eq_zero_of_le h) k f) p ≫
        (brownModelTwistedCellularHomologyIso τ H hC hN k e' n p h).hom =
      (brownModelTwistedCellularHomologyIso τ H hC hM k e n p h).hom ≫
        HomologicalComplex.homologyMap (twistedCellularChainComplexCoefficientMap C
          ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).map
            η)) n := by
  simp only [brownModelTwistedCellularHomologyIso, Iso.trans_hom,
    HomologicalComplex.homologyMapIso_hom, Category.assoc]
  rw [← HomologicalComplex.homologyMap_comp_assoc,
    brownModelIndexCohomologyComplexIso_hom_naturality τ H hC hM k e e' f η hη,
    HomologicalComplex.homologyMap_comp_assoc,
    HomologicalComplex.extendHomologyIso_hom_naturality]

end Naturality

end Brown

section Serre

variable {E : Type} [TopologicalSpace E] {B : Type} [TopologicalSpace B] [T2Space B] {b : B}
  {C : Set B} [CWComplex C] (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween B b (map n j 0))
  {R : Type} [CommRing R] (hC : pathComponent b ⊆ C) (p : C(E, B))
  {L : LocalCoefficientSystem.{0, 0, 0} R (TopCat.of B)}

/-- **The second page of the Serre spectral sequence is homology with local coefficients.** Let
`C ⊆ B` be a CW complex containing the path component of `b` and `p : E → B` a map, and let `L` be
a local system on `B` whose fibre at `b` is identified, by `e`, with the homology `H_q(F'_b)` of the
fibre of the Moore-path replacement of `p`, as representations of the fundamental group. Then the
object at `(i, j)` of the second page (Mathlib's page `3`) of the Serre spectral sequence on cubical
chains of the end point map `E' → B`, in the classical position `E²_{n,q}` with `n = j + 1 ≥ 0`
and `-q = i + 2j + 1`, is the singular homology `H_n(C; L|_C)` of `C` with coefficients in the
restriction of `L`. -/
def cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology (i j : ℤ) (n : ℕ)
    (hn : (n : ℤ) = j + 1)
    (e : (L.monodromyRepresentation b).Equiv
      ((cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b)
        R).cohomologyGradingRepresentation (i + 2 * j + 1))) :
    ((TopCat.cubicalSerreSpectralSequence C (TopCat.ofHom (endpoint p)) R).page 3).X (i, j) ≅
      (complexBasePair C).twistedHomology
        ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).obj L)
        n :=
  brownModelSerreSecondPageXIso (H := PUnit.{1}) τ hC p i j ≪≫
    brownModelTwistedCellularHomologyIso (X := TopCat.of B) τ PUnit.{1} hC _ (i + 2 * j + 1) e n
      (j + 1) hn ≪≫
    twistedCellularSingularHomologyIso C _ n

/-- `TauCeti.cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology` is the composite of the
identification `TauCeti.brownModelSerreSecondPageXIso` of the second page with the homology of the
classical complex of Brown's cocycle, `TauCeti.brownModelTwistedCellularHomologyIso`, and the
comparison `TauCeti.twistedCellularSingularHomologyIso` of cellular with singular homology. -/
theorem cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology_eq (i j : ℤ) (n : ℕ)
    (hn : (n : ℤ) = j + 1)
    (e : (L.monodromyRepresentation b).Equiv
      ((cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b)
        R).cohomologyGradingRepresentation (i + 2 * j + 1))) :
    cubicalSerreSpectralSequenceSecondPageXIsoTwistedHomology τ hC p i j n hn e =
      brownModelSerreSecondPageXIso (H := PUnit.{1}) τ hC p i j ≪≫
        brownModelTwistedCellularHomologyIso (X := TopCat.of B) τ PUnit.{1} hC _ (i + 2 * j + 1)
          e n (j + 1) hn ≪≫
        twistedCellularSingularHomologyIso C _ n :=
  (rfl)

end Serre

end TauCeti
