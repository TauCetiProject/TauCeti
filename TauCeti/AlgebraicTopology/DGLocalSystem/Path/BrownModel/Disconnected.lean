/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.Algebra.Homology.Embedding.MapExtend
public import TauCeti.AlgebraicTopology.DGLocalSystem.Components
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.BaseChange
public import TauCeti.AlgebraicTopology.Singular.Cubical.Additivity
public import TauCeti.Topology.PathSpace.Moore.Replacement.Restrict

/-!
# Brown's theorem over a base that is not path connected

Let `p : E → B` be a continuous map to a space `B` that need not be path connected, with a
basepoint `b_c` chosen in each path component `c` of `B` (`TauCeti.PathComponentBasepoints`). The
DG local system of `p` is then the family `c ↦ C_*(F'_{b_c})` of the DG local systems of `p` at the
chosen basepoints (`TauCeti.fibrationLocalSystem`), and a family of Brown models `M_c` at the chosen
basepoints (`TauCeti.BrownModel`) computes the homology of `B` with these coefficients as the
twisted complex `⨁_c C_*(F'_{b_c}) ⊗ K_{M_c}` (`TauCeti.DGLocalSystemFamily.twistedComplex`).
The fibration comparisons of the components, followed by the projections to `E`, assemble into a
cochain map to the chains on `E`
(`TauCeti.BrownModel.projFibrationComparisonFamilyCochainMap`), and this is a quasi-isomorphism
(`TauCeti.BrownModel.quasiIso_projFibrationComparisonFamilyCochainMap`). So the homology of `B`
with coefficients in the DG local system of `p` is the homology of `E`
(`TauCeti.BrownModel.fibrationFamilyHomologyIso`), with no fibration hypothesis on `p` and no
condition on the path components of `B`, which need not be open. The main example is the free loop
space of a manifold, whose path components are the free homotopy classes of loops.

The proof splits `E` along the path components of `B`. Let `E_c` be the set of points of `E` over
the path component `c`.

* A singular cube of `E` lies over a single path component of `B`, so the cubical chains of `E` are
  the direct sum of the cubical chains of the pieces `E_c`
  (`TauCeti.isColimitCofanNormalizedCubicalChainComplex`).
* A point `(e, γ)` of the fibre `F'_{b_c}` of the Moore-path replacement of `p` has `γ` joining
  `p e` to `b_c`, so `e ∈ E_c` (`TauCeti.MooreReplacement.Fiber.subtypeValHomeomorph`), and the
  inclusion `E_c → E` induces a quasi-isomorphism of DG local systems at `b_c`
  (`TauCeti.isQuasiIso_fibrationLocalSystemMap_subtypeVal`).
* The restriction of `p` to `E_c` has its values in the path component of `b_c`, where Brown's
  theorem holds
  (`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap_of_mem_pathComponent`).

## Main definitions

* `TauCeti.BrownModel.projFibrationComparisonFamilyCochainMap M p`: the cochain map
  `⨁_c C_*(F'_{b_c}) ⊗ K_{M_c} → C_*(E)`.
* `TauCeti.BrownModel.fibrationFamilyHomologyIso M p n`: the isomorphism from the homology of `B`
  with coefficients in the DG local system of `p` to `H_n(E)`.

## Main results

* `TauCeti.isQuasiIso_fibrationLocalSystemMap_subtypeVal`: the points of `E` over the path
  component of `b` carry the DG local system of `p` at `b`.
* `TauCeti.BrownModel.quasiIso_projFibrationComparisonFamilyCochainMap`: Brown's theorem over a
  base that is not path connected.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.2 (Theorem 7.2.1) and
  Chapter 13.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

open MooreReplacement

/-! ### The DG local system of the points over a path component -/

section Restrict

universe u

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]

variable (R : Type u) [CommRing R]

/-- **The DG local system of the points over a path component.** If `S` contains every point of
`E` whose image is joined to `b`, for instance the points over the path component of `b`, the
inclusion `S → E` induces a quasi-isomorphism from the DG local system at `b` of the restriction of
`p` to `S` to that of `p`. -/
theorem isQuasiIso_fibrationLocalSystemMap_subtypeVal (p : C(E, B)) (b : B) {S : Set E}
    (hS : ∀ e, Joined (p e) b → e ∈ S) :
    DGRightModuleCat.IsQuasiIso
      (fibrationLocalSystemMap R (b := b) (p' := p) (ContinuousMap.subtypeVal S) rfl) :=
  isQuasiIso_of_apply_eq (G' := MooreLoopSpace B b) R _
    (Fiber.subtypeValHomeomorph S hS).toHomotopyEquiv fun x ↦ by
      rw [fibrationLocalSystemMap_apply]
      congr 2
      exact ContinuousMap.ext fun y ↦ (congrFun ((Homeomorph.coe_toHomotopyEquiv _).trans
        (Fiber.coe_subtypeValHomeomorph hS)) y).symm

end Restrict

namespace BrownModel

open DGLocalSystemFamily

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {β : PathComponentBasepoints B}
  {H : Type*} {R : Type} [CommRing R] {P : ZerothHomotopy B → Type} {ind : ∀ c, P c → ℤ}
  (M : ∀ c, BrownModel B (β.point c) H R (P c) (ind c)) (p : C(E, B))

/-- **The fibration comparison over all the path components**, from the twisted complex
`⨁_c C_*(F'_{b_c}) ⊗ K_{M_c}` of a family of Brown models at the chosen basepoints, with
coefficients in the DG local systems of `p` at these basepoints, to the chains on `E`: on the
summand of each path component, the fibration comparison of `M_c` followed by the projection
`E' → E` (`TauCeti.BrownModel.projFibrationComparisonCochainMap`). -/
def projFibrationComparisonFamilyCochainMap :
    twistedComplex (fun c ↦ (M c).cocycle) (fun c ↦ fibrationLocalSystem R p (β.point c)) ⟶
      ((normalizedCubicalChainComplex R).obj (TopCat.of E)).extend
        ComplexShape.embeddingDownNat :=
  Sigma.desc fun c ↦ (M c).projFibrationComparisonCochainMap p

/-- On the summand of the path component `c`, the fibration comparison over all the path
components is the fibration comparison of `M_c`. -/
@[reassoc (attr := simp)]
theorem twistedComplexι_projFibrationComparisonFamilyCochainMap (c : ZerothHomotopy B) :
    twistedComplexι (fun c ↦ (M c).cocycle) (fun c ↦ fibrationLocalSystem R p (β.point c)) c ≫
        projFibrationComparisonFamilyCochainMap M p =
      (M c).projFibrationComparisonCochainMap p :=
  twistedComplexι_desc _ _ _ c

/-- The points of `E` over the path component `c` of `B`. -/
private abbrev piece (c : ZerothHomotopy B) : Set E :=
  (fun e ↦ ZerothHomotopy.mk (p e)) ⁻¹' {c}

/-- Over each piece, Brown's theorem holds, since `p` takes the points over `c` into the path
component of `b_c`. -/
private theorem quasiIso_sigmaMap_piece :
    QuasiIso (Limits.Sigma.map fun c ↦
      (M c).projFibrationComparisonCochainMap (p.comp (ContinuousMap.subtypeVal (piece p c)))) := by
  refine (quasiIso_iff _).2 fun n ↦ (quasiIsoAt_sigmaMap_iff _).2 fun c ↦ ?_
  have := (M c).quasiIso_projFibrationComparisonCochainMap_of_mem_pathComponent
    (p.comp (ContinuousMap.subtypeVal (piece p c)))
      fun e ↦ ZerothHomotopy.mk_eq_mk_iff.1 ((β.mk_point c).trans e.property.symm)
  infer_instance

omit M in
/-- The chains on `E` are the direct sum of the chains on the pieces over the path components of
`B`, after reindexing as cochain complexes. -/
private theorem isIso_sigmaDesc_extendMap_piece :
    IsIso (Sigma.desc fun c ↦ HomologicalComplex.extendMap
      ((normalizedCubicalChainComplex R).map (TopCat.ofHom (ContinuousMap.subtypeVal (piece p c))))
        ComplexShape.embeddingDownNat) :=
  (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc _).1 ⟨(isColimitMapCoconeCofanMkEquiv _ _ _)
    (isColimitOfPreserves (ComplexShape.embeddingDownNat.extendFunctor _)
      (isColimitCofanNormalizedCubicalChainComplex R
        fun _ _ h ↦ ZerothHomotopy.mk_eq_mk_iff.2 (h.map p.continuous)))⟩

/-- The morphism of coefficient families induced by the inclusions of the pieces over the path
components of `B`. -/
private abbrev pieceCoefficientMap :
    (fun c ↦ fibrationLocalSystem R (p.comp (ContinuousMap.subtypeVal (piece p c))) (β.point c) :
      DGLocalSystemFamily β R) ⟶ fun c ↦ fibrationLocalSystem R p (β.point c) :=
  fun c ↦ fibrationLocalSystemMap R (ContinuousMap.subtypeVal (piece p c)) rfl

/-- After the change of coefficients to the pieces, the fibration comparison over all the path
components factors through the comparisons over the pieces and the inclusions of their chains. -/
private theorem twistedComplexMap_pieceCoefficientMap_comp :
    twistedComplexMap (fun c ↦ (M c).cocycle) (pieceCoefficientMap (β := β) (R := R) p) ≫
        projFibrationComparisonFamilyCochainMap M p =
      (Limits.Sigma.map fun c ↦
        (M c).projFibrationComparisonCochainMap (p.comp (ContinuousMap.subtypeVal (piece p c)))) ≫
        Sigma.desc fun c ↦ HomologicalComplex.extendMap ((normalizedCubicalChainComplex R).map
          (TopCat.ofHom (ContinuousMap.subtypeVal (piece p c)))) ComplexShape.embeddingDownNat := by
  refine twistedComplex_hom_ext _ fun c ↦ ?_
  rw [twistedComplexι_twistedComplexMap_assoc,
    twistedComplexι_projFibrationComparisonFamilyCochainMap,
    coefficientCochainComplexMap_comp_projFibrationComparisonCochainMap, twistedComplexι_def,
    Sigma.ι_map_assoc, Sigma.ι_comp_desc]

/-- **Brown's theorem over a base that is not path connected.** For every map `p : E → B` and every
family of Brown models `M_c` at the chosen basepoints of the path components of `B`, the fibration
comparison over all the path components is a quasi-isomorphism from the twisted complex
`⨁_c C_*(F'_{b_c}) ⊗ K_{M_c}` to the chains on `E`. -/
instance quasiIso_projFibrationComparisonFamilyCochainMap :
    QuasiIso (projFibrationComparisonFamilyCochainMap M p) := by
  -- The inclusions of the pieces induce quasi-isomorphisms of coefficients, and after this change
  -- of coefficients the comparison is that of the pieces followed by an isomorphism.
  have := quasiIso_twistedComplexMap (fun c ↦ (M c).cocycle) (fun c ↦ (M c).wellFounded)
    (φ := pieceCoefficientMap (β := β) (R := R) p) fun c ↦
      isQuasiIso_fibrationLocalSystemMap_subtypeVal R p _ fun e h ↦
        Set.mem_singleton_iff.2 ((ZerothHomotopy.mk_eq_mk_iff.2 h).trans (β.mk_point c))
  have := quasiIso_sigmaMap_piece M p
  have := isIso_sigmaDesc_extendMap_piece (R := R) p
  have : QuasiIso (twistedComplexMap _ (pieceCoefficientMap (β := β) (R := R) p) ≫
      projFibrationComparisonFamilyCochainMap M p) := by
    rw [twistedComplexMap_pieceCoefficientMap_comp]
    infer_instance
  exact quasiIso_of_comp_left (twistedComplexMap _ (pieceCoefficientMap (β := β) (R := R) p)) _

/-- **Brown's theorem in homology over a base that is not path connected.** For every map
`p : E → B` and every family of Brown models `M_c` at the chosen basepoints of the path components
of `B`, the homology in degree `-n` of the twisted complex `⨁_c C_*(F'_{b_c}) ⊗ K_{M_c}`, the
homology of `B` with coefficients in the DG local system of `p`, is isomorphic to the cubical
singular homology `H_n(E)` of the total space, through the fibration comparison. -/
def fibrationFamilyHomologyIso (n : ℕ) :
    (twistedComplex (fun c ↦ (M c).cocycle)
        (fun c ↦ fibrationLocalSystem R p (β.point c))).homology (-n) ≅
      ((normalizedCubicalChainComplex R).obj (TopCat.of E)).homology n :=
  isoOfQuasiIsoAt (projFibrationComparisonFamilyCochainMap M p) (-n) ≪≫
    ((normalizedCubicalChainComplex R).obj (TopCat.of E)).extendHomologyIso
      ComplexShape.embeddingDownNat rfl

/-- On the homology of the summand of the path component `c`, the isomorphism
`TauCeti.BrownModel.fibrationFamilyHomologyIso` is induced by the fibration comparison of `M_c`. -/
@[reassoc]
theorem homologyMap_twistedComplexι_fibrationFamilyHomologyIso_hom (c : ZerothHomotopy B)
    (n : ℕ) :
    HomologicalComplex.homologyMap
        (twistedComplexι (fun c ↦ (M c).cocycle) (fun c ↦ fibrationLocalSystem R p (β.point c)) c)
        (-n) ≫ (fibrationFamilyHomologyIso M p n).hom =
      HomologicalComplex.homologyMap ((M c).projFibrationComparisonCochainMap p) (-n) ≫
        (((normalizedCubicalChainComplex R).obj (TopCat.of E)).extendHomologyIso
          ComplexShape.embeddingDownNat rfl).hom := by
  rw [fibrationFamilyHomologyIso, Iso.trans_hom, isoOfQuasiIsoAt_hom,
    ← HomologicalComplex.homologyMap_comp_assoc,
    twistedComplexι_projFibrationComparisonFamilyCochainMap]

end BrownModel

end TauCeti
