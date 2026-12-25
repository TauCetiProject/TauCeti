/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.ChernWeil.Product
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Prod
import TauCeti.Geometry.Lie.Tangent.Bracket
import TauCeti.Geometry.Manifold.Algebra.Monoid
import TauCeti.Geometry.Manifold.DeRham.Cast

/-!
# The Whitney formula for Chern–Weil forms

Let `P` be a principal `G`-bundle and `Q` a principal `H`-bundle over `B`, with connection forms `A`
and `A'`. On the fibre product `P ×_B Q`, a principal `(G × H)`-bundle, there is the product
connection `(A, A')` (`TauCeti.PrincipalBundle.FiberProd.prodForm`). For invariant polynomials `f`
on `𝔤` and `g` on `𝔥`, extended to `𝔤 × 𝔥` along the projections, the Chern–Weil forms of `(A, A')`
are those of the factors:

* `cw_{(A, A')}(pr₁^* f) = cw_A(f)` and `cw_{(A, A')}(pr₂^* g) = cw_{A'}(g)`
  (`TauCeti.PrincipalBundle.IsConnectionForm.chernWeilForm_prodForm_comap_fst`,
  `TauCeti.PrincipalBundle.IsConnectionForm.chernWeilForm_prodForm_comap_snd`);
* the form of the product `pr₁^* f · pr₂^* g` is `cw_A(f) ∧ cw_{A'}(g)`
  (`TauCeti.PrincipalBundle.IsConnectionForm.chernWeilForm_prodForm_pair`).

**Block-diagonal connections.** Let `ρ : G × H → K` be a smooth homomorphism, for instance the
inclusion `(g, h) ↦ diag(g, h)` of `GL_m × GL_n` in `GL_(m + n)`, and let `C` be a connection form
on a principal `K`-bundle `R` with `Φ^* C = dρ ∘ (A, A')` for a map `Φ : P ×_B Q → R` over `B`. For
frame bundles this is the direct sum of two connections on a direct sum of vector bundles. If an
invariant polynomial `c` on `𝔨` satisfies

`c(dρ(X, Y)) = ∑ᵢ aᵢ(X) bᵢ(Y)`,

then `cw_C(c) = ∑ᵢ cw_A(aᵢ) ∧ cw_{A'}(bᵢ)`
(`TauCeti.PrincipalBundle.IsConnectionForm.chernWeilForm_eq_sum_wedgeWith`), and the same holds for
the classes in de Rham cohomology
(`TauCeti.PrincipalBundle.IsConnectionForm.chernWeilClass_eq_sum_wedge`). For the coefficients of
the characteristic polynomial of a block-diagonal matrix, whose values are
`c_n(X ⊕ Y) = ∑_{i + j = n} c_i(X) c_j(Y)`, this is the Whitney formula. If instead
`c(dρ(X, Y)) = a(X) + b(Y)`, as for the traces `tr(X^k)`, then `cw_C(c) = cw_A(a) + cw_{A'}(b)`
(`TauCeti.PrincipalBundle.IsConnectionForm.chernWeilForm_eq_add`,
`TauCeti.PrincipalBundle.IsConnectionForm.chernWeilClass_eq_add`).

A connection `C` with `Φ^* C = dρ ∘ (A, A')` exists and is unique when `Φ` is equivariant along `ρ`
(`TauCeti.PrincipalBundle.pushforwardForm`).

## References

* Johan L. Dupont, *Curvature and Characteristic Classes*, Theorem 7.3 (the axioms of the
  Chern–Weil Chern classes).
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (fiberwiseMap proj)

namespace TauCeti.PrincipalBundle.IsConnectionForm

variable {B G H : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  [Group H] [TopologicalSpace H] [ChartedSpace HH H]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {Q : B → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [LieGroup IH ∞ H]
  [ContMDiffFiberBundle ∞ G P IB IG] [ContMDiffFiberBundle ∞ H Q IB IH]
  [IB.Boundaryless] [IG.Boundaryless] [IH.Boundaryless]
  [FiniteDimensional ℝ EG] [FiniteDimensional ℝ EH]
  {W W₁ W₂ : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W₁]
  [NormedSpace ℝ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] {k l n : ℕ}
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  {A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1}
  {β : EG →L[ℝ] EG →L[ℝ] EG} {hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆}
  {β' : EH →L[ℝ] EH →L[ℝ] EH} {hβ' : ∀ a b : GroupLieAlgebra IH H, β' a b = ⁅a, b⁆}

/-! ### The product connection -/

section Prod

variable {βprod : EG × EH →L[ℝ] EG × EH →L[ℝ] EG × EH}
  {hβprod : ∀ a b : GroupLieAlgebra (IG.prod IH) (G × H), βprod a b = ⁅a, b⁆}

/-- The Chern–Weil forms of the product connection `(A, A')` for polynomials on the Lie algebra of
the first factor are those of `A`. -/
theorem chernWeilForm_prodForm_comap_fst (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (f : Lie.invariantPolynomials IG G W k) :
    (hA.prodForm hA').chernWeilForm hβprod
        (Lie.invariantPolynomialComap (I' := IG.prod IH) (MonoidHom.fst G H) f) =
      hA.chernWeilForm hβ f := by
  have h := hA.chernWeilForm_eq_of_eq_mapCoeff (hβ := hβ) (hA.prodForm hA') hβprod
    (ContMDiffMonoidMorphism.fst (I := IG) (I' := IH) (n := ∞) (G := G) (G' := H))
    FiberProd.contMDiff_fiberwiseMap_fst
    (fun x ↦ congrArg TotalSpace.proj (ManifoldTotalSpace.homeomorph_symm_fiberwiseMap _ x))
    ((FiberProd.mapCoeff_fst_prodForm A A').symm.trans <| by
      rw [ContMDiffMonoidMorphism.toMonoidHom_fst, MonoidHom.groupLieAlgebraMap_fst]
      -- The Lie algebras `GroupLieAlgebra IG G` and `GroupLieAlgebra IH H` are `EG` and `EH`.
      rfl) f
  rw [ContMDiffMonoidMorphism.toMonoidHom_fst] at h
  exact h.symm

/-- The Chern–Weil forms of the product connection `(A, A')` for polynomials on the Lie algebra of
the second factor are those of `A'`. -/
theorem chernWeilForm_prodForm_comap_snd (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (g : Lie.invariantPolynomials IH H W k) :
    (hA.prodForm hA').chernWeilForm hβprod
        (Lie.invariantPolynomialComap (I' := IG.prod IH) (MonoidHom.snd G H) g) =
      hA'.chernWeilForm hβ' g := by
  have h := hA'.chernWeilForm_eq_of_eq_mapCoeff (hβ := hβ') (hA.prodForm hA') hβprod
    (ContMDiffMonoidMorphism.snd (I := IG) (I' := IH) (n := ∞) (G := G) (G' := H))
    FiberProd.contMDiff_fiberwiseMap_snd
    (fun x ↦ congrArg TotalSpace.proj (ManifoldTotalSpace.homeomorph_symm_fiberwiseMap _ x))
    ((FiberProd.mapCoeff_snd_prodForm A A').symm.trans <| by
      rw [ContMDiffMonoidMorphism.toMonoidHom_snd, MonoidHom.groupLieAlgebraMap_snd]
      -- The Lie algebras `GroupLieAlgebra IG G` and `GroupLieAlgebra IH H` are `EG` and `EH`.
      rfl) g
  rw [ContMDiffMonoidMorphism.toMonoidHom_snd] at h
  exact h.symm

/-- **The external product formula**: for the product connection `(A, A')` and polynomials `f` on
`𝔤` and `g` on `𝔥`, the Chern–Weil form of `(X, Y) ↦ μ(f(X), g(Y))` is the wedge product of
`cw_A(f)` and `cw_{A'}(g)` paired by `μ`. -/
theorem chernWeilForm_prodForm_pair (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (μ : W₁ →L[ℝ] W₂ →L[ℝ] W) (f : Lie.invariantPolynomials IG G W₁ k)
    (g : Lie.invariantPolynomials IH H W₂ l) :
    (hA.prodForm hA').chernWeilForm hβprod (Lie.invariantPolynomialPair μ
        (Lie.invariantPolynomialComap (I' := IG.prod IH) (MonoidHom.fst G H) f)
        (Lie.invariantPolynomialComap (I' := IG.prod IH) (MonoidHom.snd G H) g)) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm IB B W q) (Nat.mul_add 2 k l).symm
        (SmoothForm.wedgeWith μ (hA.chernWeilForm hβ f) (hA'.chernWeilForm hβ' g)) := by
  rw [chernWeilForm_invariantPolynomialPair, chernWeilForm_prodForm_comap_fst (hβ := hβ) hA hA',
    chernWeilForm_prodForm_comap_snd (hβ' := hβ') hA hA']

end Prod

/-! ### Block-diagonal connections -/

section BlockDiagonal

variable {K : Type*} {EK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  {HK : Type*} [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K]
  {R : B → Type*} [TopologicalSpace (TotalSpace K R)] [∀ b, TopologicalSpace (R b)]
  [FiberBundle K R] [∀ b, MulAction Kᵐᵒᵖ (R b)] [PrincipalBundle K R]
  [LieGroup IK ∞ K] [ContMDiffFiberBundle ∞ K R IB IK] [IK.Boundaryless] [FiniteDimensional ℝ EK]
  {C : SmoothForm (IB.prod IK) (ManifoldTotalSpace K R) EK 1} {βK : EK →L[ℝ] EK →L[ℝ] EK}
  {hβK : ∀ a b : GroupLieAlgebra IK K, βK a b = ⁅a, b⁆}
  {ρ : ContMDiffMonoidMorphism (IG.prod IH) IK ∞ (G × H) K} {Φ : ∀ b, FiberProd P Q b → R b}
  {hΦ : ContMDiff (IB.prod (IG.prod IH)) (IB.prod IK) ∞ (fiberwiseMap (F := G × H) (F' := K) Φ)}

/-- For a connection `C` with `Φ^* C = dρ ∘ (A, A')`, the Chern–Weil form of `c` is that of the
product connection `(A, A')` and `ρ^* c`. -/
private theorem chernWeilForm_eq_prodForm (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (hC : IsConnectionForm C) {βprod : EG × EH →L[ℝ] EG × EH →L[ℝ] EG × EH}
    (hβprod : ∀ a b : GroupLieAlgebra (IG.prod IH) (G × H), βprod a b = ⁅a, b⁆)
    (hΦC : SmoothForm.mpullback _ hΦ C = SmoothForm.mapCoeff (F := EG × EH) (G := EK)
      (ρ.toMonoidHom.groupLieAlgebraMap (IG.prod IH) IK) (FiberProd.prodForm A A'))
    (c : Lie.invariantPolynomials IK K W n) :
    hC.chernWeilForm hβK c = (hA.prodForm hA').chernWeilForm hβprod
      (Lie.invariantPolynomialComap ρ.toMonoidHom c) :=
  hC.chernWeilForm_eq_of_eq_mapCoeff (hA.prodForm hA') hβprod ρ hΦ
    (fun x ↦ congrArg TotalSpace.proj (ManifoldTotalSpace.homeomorph_symm_fiberwiseMap _ x)) hΦC c

/-- **The Whitney formula for Chern–Weil forms.** Let `C` be a connection form on a principal
`K`-bundle which is block-diagonal: `Φ^* C = dρ ∘ (A, A')` for a homomorphism `ρ : G × H → K`. If
the invariant polynomial `c` satisfies `c(dρ(X, Y)) = ∑ᵢ μ(aᵢ(X), bᵢ(Y))`, then its Chern–Weil form
is the sum of the wedge products, paired by `μ`, of the forms of `aᵢ` for `A` and of `bᵢ` for `A'`.
The degrees `p i` of `aᵢ` and `q i` of `bᵢ` add up to the degree of `c`. -/
theorem chernWeilForm_eq_sum_wedgeWith (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (hC : IsConnectionForm C)
    (hΦC : SmoothForm.mpullback _ hΦ C = SmoothForm.mapCoeff (F := EG × EH) (G := EK)
      (ρ.toMonoidHom.groupLieAlgebraMap (IG.prod IH) IK) (FiberProd.prodForm A A'))
    (μ : W₁ →L[ℝ] W₂ →L[ℝ] W) (c : Lie.invariantPolynomials IK K W n) {ι : Type*} (s : Finset ι)
    {p q : ι → ℕ} (hpq : ∀ i, p i + q i = n) (a : ∀ i, Lie.invariantPolynomials IG G W₁ (p i))
    (b : ∀ i, Lie.invariantPolynomials IH H W₂ (q i))
    (hc : ∀ X : EG × EH, c.val (fun _ ↦ ρ.toMonoidHom.groupLieAlgebraMap (IG.prod IH) IK X) =
      ∑ i ∈ s, μ ((a i).val fun _ ↦ X.1) ((b i).val fun _ ↦ X.2)) :
    hC.chernWeilForm hβK c = ∑ i ∈ s,
      LinearEquiv.cast (R := ℝ) (M := fun d : ℕ ↦ SmoothForm IB B W d)
        ((Nat.mul_add 2 (p i) (q i)).symm.trans (congrArg (2 * ·) (hpq i)))
        (SmoothForm.wedgeWith μ (hA.chernWeilForm hβ (a i)) (hA'.chernWeilForm hβ' (b i))) := by
  have : LieGroup (IG.prod IH) (minSmoothness ℝ 3) (G × H) :=
    LieGroup.of_le (n := ∞) (by simp)
  have hβprod := GroupLieAlgebra.bracketCLM_apply (𝕜 := ℝ) (IG.prod IH) (G × H)
  have hcomap : Lie.invariantPolynomialComap (I' := IG.prod IH) ρ.toMonoidHom c = ∑ i ∈ s,
      LinearEquiv.cast (R := ℝ)
        (M := fun d : ℕ ↦ Lie.invariantPolynomials (IG.prod IH) (G × H) W d) (hpq i)
        (Lie.invariantPolynomialPair μ
          (Lie.invariantPolynomialComap (I' := IG.prod IH) (MonoidHom.fst G H) (a i))
          (Lie.invariantPolynomialComap (I' := IG.prod IH) (MonoidHom.snd G H) (b i))) := by
    refine Lie.invariantPolynomials_ext fun X ↦ ?_
    rw [Lie.invariantPolynomialComap_apply, hc X, Submodule.coe_sum,
      sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Lie.invariantPolynomials_cast_apply, Function.comp_def,
      Lie.invariantPolynomialPair_apply_const,
      Lie.invariantPolynomialComap_apply, Lie.invariantPolynomialComap_apply,
      MonoidHom.groupLieAlgebraMap_fst, MonoidHom.groupLieAlgebraMap_snd]
    -- The projections of `GroupLieAlgebra (IG.prod IH) (G × H)` are those of `EG × EH`.
    rfl
  rw [chernWeilForm_eq_prodForm hA hA' hC hβprod hΦC, hcomap, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [chernWeilForm_cast, chernWeilForm_prodForm_pair (hβ := hβ) (hβ' := hβ') hA hA']
  simp only [LinearEquiv.cast_apply, cast_cast]

/-- **The Whitney formula for Chern–Weil classes.** For a block-diagonal connection form `C`,
`Φ^* C = dρ ∘ (A, A')`, and an invariant polynomial `c` with `c(dρ(X, Y)) = ∑ᵢ aᵢ(X) bᵢ(Y)`, the
de Rham class of `c` is the sum of the wedge products of the classes of `aᵢ` for `A` and of `bᵢ` for
`A'`. By `TauCeti.PrincipalBundle.IsConnectionForm.chernWeilClass_eq` the classes do not depend on
the connections. -/
theorem chernWeilClass_eq_sum_wedge (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (hC : IsConnectionForm C)
    (hΦC : SmoothForm.mpullback _ hΦ C = SmoothForm.mapCoeff (F := EG × EH) (G := EK)
      (ρ.toMonoidHom.groupLieAlgebraMap (IG.prod IH) IK) (FiberProd.prodForm A A'))
    (c : Lie.invariantPolynomials IK K ℝ n) {ι : Type*} (s : Finset ι)
    {p q : ι → ℕ} (hpq : ∀ i, p i + q i = n) (a : ∀ i, Lie.invariantPolynomials IG G ℝ (p i))
    (b : ∀ i, Lie.invariantPolynomials IH H ℝ (q i))
    (hc : ∀ X : EG × EH, c.val (fun _ ↦ ρ.toMonoidHom.groupLieAlgebraMap (IG.prod IH) IK X) =
      ∑ i ∈ s, (a i).val (fun _ ↦ X.1) * (b i).val fun _ ↦ X.2) :
    hC.chernWeilClass hβK c = ∑ i ∈ s,
      LinearEquiv.cast (R := ℝ) (M := fun d : ℕ ↦ deRhamCohomology IB B d)
        ((Nat.mul_add 2 (p i) (q i)).symm.trans (congrArg (2 * ·) (hpq i)))
        (deRhamCohomology.wedge IB B (2 * p i) (2 * q i) (hA.chernWeilClass hβ (a i))
          (hA'.chernWeilClass hβ' (b i))) := by
  simp only [chernWeilClass_apply, deRhamCohomology.wedge_mk, deRhamCohomology.cast_mk]
  rw [← map_sum]
  refine congrArg _ (Subtype.ext ?_)
  refine (hA.chernWeilForm_eq_sum_wedgeWith (hβ := hβ) (hβ' := hβ') hA' hC hΦC
    (ContinuousLinearMap.mul ℝ ℝ) c s hpq a b hc).trans ?_
  rw [Submodule.coe_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg (LinearEquiv.cast (R := ℝ) (M := fun d : ℕ ↦ SmoothForm IB B ℝ d) _)
      (SmoothForm.wedge_def _ _).symm

/-- **Additivity of Chern–Weil forms on block-diagonal connections.** If `Φ^* C = dρ ∘ (A, A')` and
the invariant polynomial `c` satisfies `c(dρ(X, Y)) = a(X) + b(Y)`, then its Chern–Weil form is the
sum of those of `a` for `A` and of `b` for `A'`. This applies to the traces `c(X) = tr(X^k)`
(`TauCeti.Lie.traceInvariantPolynomial_apply_groupLieAlgebraMap`), so the trace-character forms are
additive. -/
theorem chernWeilForm_eq_add (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (hC : IsConnectionForm C)
    (hΦC : SmoothForm.mpullback _ hΦ C = SmoothForm.mapCoeff (F := EG × EH) (G := EK)
      (ρ.toMonoidHom.groupLieAlgebraMap (IG.prod IH) IK) (FiberProd.prodForm A A'))
    (c : Lie.invariantPolynomials IK K W n) (a : Lie.invariantPolynomials IG G W n)
    (b : Lie.invariantPolynomials IH H W n)
    (hc : ∀ X : EG × EH, c.val (fun _ ↦ ρ.toMonoidHom.groupLieAlgebraMap (IG.prod IH) IK X) =
      a.val (fun _ ↦ X.1) + b.val fun _ ↦ X.2) :
    hC.chernWeilForm hβK c = hA.chernWeilForm hβ a + hA'.chernWeilForm hβ' b := by
  have : LieGroup (IG.prod IH) (minSmoothness ℝ 3) (G × H) :=
    LieGroup.of_le (n := ∞) (by simp)
  have hβprod := GroupLieAlgebra.bracketCLM_apply (𝕜 := ℝ) (IG.prod IH) (G × H)
  have hcomap : Lie.invariantPolynomialComap (I' := IG.prod IH) ρ.toMonoidHom c =
      Lie.invariantPolynomialComap (I' := IG.prod IH) (MonoidHom.fst G H) a +
        Lie.invariantPolynomialComap (I' := IG.prod IH) (MonoidHom.snd G H) b := by
    refine Lie.invariantPolynomials_ext fun X ↦ ?_
    rw [Lie.invariantPolynomialComap_apply, hc X, Submodule.coe_add,
      add_apply, Lie.invariantPolynomialComap_apply,
      Lie.invariantPolynomialComap_apply, MonoidHom.groupLieAlgebraMap_fst,
      MonoidHom.groupLieAlgebraMap_snd]
    -- The projections of `GroupLieAlgebra (IG.prod IH) (G × H)` are those of `EG × EH`.
    rfl
  rw [chernWeilForm_eq_prodForm hA hA' hC hβprod hΦC, hcomap, map_add,
    chernWeilForm_prodForm_comap_fst (hβ := hβ) hA hA',
    chernWeilForm_prodForm_comap_snd (hβ' := hβ') hA hA']

/-- **Additivity of Chern–Weil classes on block-diagonal connections**: under the hypotheses of
`TauCeti.PrincipalBundle.IsConnectionForm.chernWeilForm_eq_add` for real-valued polynomials, the de
Rham class of `c` is the sum of those of `a` for `A` and of `b` for `A'`. -/
theorem chernWeilClass_eq_add (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (hC : IsConnectionForm C)
    (hΦC : SmoothForm.mpullback _ hΦ C = SmoothForm.mapCoeff (F := EG × EH) (G := EK)
      (ρ.toMonoidHom.groupLieAlgebraMap (IG.prod IH) IK) (FiberProd.prodForm A A'))
    (c : Lie.invariantPolynomials IK K ℝ n) (a : Lie.invariantPolynomials IG G ℝ n)
    (b : Lie.invariantPolynomials IH H ℝ n)
    (hc : ∀ X : EG × EH, c.val (fun _ ↦ ρ.toMonoidHom.groupLieAlgebraMap (IG.prod IH) IK X) =
      a.val (fun _ ↦ X.1) + b.val fun _ ↦ X.2) :
    hC.chernWeilClass hβK c = hA.chernWeilClass hβ a + hA'.chernWeilClass hβ' b := by
  rw [chernWeilClass_apply, chernWeilClass_apply, chernWeilClass_apply, ← map_add]
  exact congrArg _ (Subtype.ext (hA.chernWeilForm_eq_add hA' hC hΦC c a b hc))

end BlockDiagonal

end TauCeti.PrincipalBundle.IsConnectionForm
