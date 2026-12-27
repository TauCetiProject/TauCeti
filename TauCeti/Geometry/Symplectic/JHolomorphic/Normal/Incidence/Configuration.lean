/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Incidence.Configuration
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Incidence

/-!
# The incidence sign of a family of embedded pseudoholomorphic curves

Let `f j : S j → X` be a finite family of smooth pseudoholomorphic embeddings of closed Riemann
surfaces into a manifold with a smooth almost complex structure `J` and a smooth metric, and let
`x i` be finitely many points of the disjoint union of the surfaces `S j`. The normal deformations
of the family are families of sections of the normal bundles, on which the linearized equation is
the direct sum of the normal Cauchy–Riemann operators of the `f j`. The **configuration sign**
(`TauCeti.SmoothEmbedding.normalConfigurationSign`) is the incidence sign
`TauCeti.IsRealCauchyRiemannOperator.configurationIncidenceSign` of this direct sum at all the
points together. It is the sign with which the family counts as one, possibly disconnected, curve
through the points `f j z`, `x i = (j, z)`.

The sign is the product of the incidence signs of the embeddings, each through the points on it
(`TauCeti.SmoothEmbedding.normalConfigurationSign_eq_prod`), and it changes neither when the points
are permuted (`TauCeti.SmoothEmbedding.normalConfigurationSign_comp_equiv`) nor when the embeddings
are (`TauCeti.SmoothEmbedding.normalConfigurationSign_sigmaCongrLeft`). By the product law it
inherits the invariance properties of `TauCeti.SmoothEmbedding.normalIncidenceSign`: it depends
neither on the bundle atlases and the exponent used to realize the operators
(`TauCeti.SmoothEmbedding.normalConfigurationSign_eq`) nor on the metric
(`TauCeti.SmoothEmbedding.normalConfigurationSign_congr_riemannianBundle`).

The embeddings are not assumed to have disjoint images: the linearized equation of a family does
not see intersections.

## Main definitions

* `TauCeti.SmoothEmbedding.normalConfigurationSign`: the incidence sign of a finite family of
  pseudoholomorphic embeddings at finitely many points of the disjoint union of the surfaces.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.1 (the normal bundle of an embedded curve) and
  Appendix A.2 (determinant lines).
-/

public section

noncomputable section

open Bundle Set Module MeasureTheory TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff ENNReal TauCeti.ComplexManifold

namespace TauCeti.SmoothEmbedding

variable {V Q H' X : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ V H'} [I'.Boundaryless]
  {κ : Type*} [Fintype κ] {S : κ → Type*} [∀ j, TopologicalSpace (S j)]
  [∀ j, ChartedSpace ℂ (S j)] [∀ j, IsManifold 𝓘(ℂ) ∞ (S j)] [∀ j, T2Space (S j)]
  [∀ j, CompactSpace (S j)] [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ Q = 2 * finrank ℂ G)]
  (f : ∀ j, SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ (S j) X) (J : SmoothAlmostComplexStructure I' X)
  (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ Q = finrank ℝ V - finrank ℝ ℂ)
  (hJ : ∀ j x, MapsTo (J (f j x)) ((f j).isImmersion.tangentRange x hn)
    ((f j).isImmersion.tangentRange x hn))
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]
  (hf : ∀ j, IsPseudoholomorphic (ofComplexManifold ℂ (S j)) J (f j))

/-- The complex structure `J_N` on the normal bundle of `f j`. -/
local notation "JN" j:max => SmoothEmbedding.normalComplexStructure (f j) hn J hdim (hJ j)

variable (Q G) in
/-- **The incidence sign of a finite family of embedded pseudoholomorphic curves** through finitely
many points `x i` of the disjoint union of the surfaces: the incidence sign
(`TauCeti.IsRealCauchyRiemannOperator.configurationIncidenceSign`) of the direct sum of the normal
Cauchy–Riemann operators of the embeddings, relative to the evaluation of families of normal
sections at all the points. As for `TauCeti.SmoothEmbedding.normalIncidenceSign`, the realization
is taken at the exponent `4` on chosen finite bundle atlases; any other choice gives the same sign
(`TauCeti.SmoothEmbedding.normalConfigurationSign_eq`). -/
def normalConfigurationSign {P : Type*} [Finite P] (x : P → Σ j, S j) : SignType :=
  letI (j : κ) := (f j).normalSpaceFiberBundle hn hdim
  letI (j : κ) := (f j).normalSpaceVectorBundle hn hdim
  letI (j : κ) := VectorBundle.restrictScalars ℝ ℂ G (JN j).Fiber
  haveI (j : κ) := (f j).contMDiffVectorBundle_normalComplexStructure hn J G (m := ∞) (by simp)
    hdim (hJ j)
  haveI : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  IsRealCauchyRiemannOperator.configurationIncidenceSign
    (F := fun _ ↦ G) (V := fun j ↦ (JN j).Fiber)
    (fun _ ↦ Classical.choice FiniteBundleAtlas.nonempty)
    (D := fun j ↦ (f j).normalCauchyRiemannOperator Q hn (ofComplexManifold ℂ (S j)) J hdim (hJ j))
    (fun j ↦ isRealCauchyRiemannOperator_normalCauchyRiemannOperator Q G (by simp) hdim (hf j))
    (fun j ↦ (f j).contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J hn hdim (hJ j)
      (hf j))
    (p := 4) (by norm_num) (by norm_num)
    (fun _ ↦ SobolevSection.HasContinuousRepresentatives.of_two_lt_mul (by norm_num)) x

/-- **The sign of a family is the product of the signs of its members.** If `σ` distributes the
points `x i` among the embeddings, `x (σ (j, i))` being the point `z j i` of `S j`, the incidence
sign of the family is the product of the incidence signs of the `f j` through the points `z j`. -/
theorem normalConfigurationSign_eq_prod {P : Type*} [Finite P] {ι : κ → Type*}
    [∀ j, Finite (ι j)] {x : P → Σ j, S j} (z : ∀ j, ι j → S j) (σ : (Σ j, ι j) ≃ P)
    (hx : ∀ j i, x (σ ⟨j, i⟩) = ⟨j, z j i⟩) :
    normalConfigurationSign Q G f J hn hdim hJ hf x =
      ∏ j, (f j).normalIncidenceSign Q G J hn hdim (hJ j) (hf j) (z j) := by
  let (j : κ) := (f j).normalSpaceFiberBundle hn hdim
  let (j : κ) := (f j).normalSpaceVectorBundle hn hdim
  let (j : κ) := VectorBundle.restrictScalars ℝ ℂ G (JN j).Fiber
  have (j : κ) := (f j).contMDiffVectorBundle_normalComplexStructure hn J G (m := ∞) (by simp)
    hdim (hJ j)
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  exact (IsRealCauchyRiemannOperator.configurationIncidenceSign_eq_prod _ _ _ (p := 4)
    (by norm_num) (by norm_num) _ z σ hx).trans <| Finset.prod_congr rfl fun j _ ↦
      ((f j).normalIncidenceSign_eq J hn hdim (hJ j) (hf j) (z j) _ (by norm_num) (by norm_num)
        _).symm

/-- **The sign of a family is the product of the signs of its members, over the fibres**: the
incidence sign of the family is the product over `j` of the incidence signs of `f j` through those
of the points `x i` which lie on `S j`. -/
theorem normalConfigurationSign_eq_prod_fiber {P : Type*} [Finite P] (x : P → Σ j, S j) :
    normalConfigurationSign Q G f J hn hdim hJ hf x =
      ∏ j, (f j).normalIncidenceSign Q G J hn hdim (hJ j) (hf j)
        fun i : {i // (x i).1 = j} ↦ i.property ▸ (x i).2 :=
  normalConfigurationSign_eq_prod f J hn hdim hJ hf _
    (Equiv.sigmaFiberEquiv fun i ↦ (x i).1) (by rintro _ ⟨i, rfl⟩; rfl)

/-- Relabelling the points does not change the incidence sign of a family of embeddings, even if
points on different curves are exchanged. -/
@[simp]
theorem normalConfigurationSign_comp_equiv {P P' : Type*} [Finite P] [Finite P']
    (x : P → Σ j, S j) (τ : P' ≃ P) :
    normalConfigurationSign Q G f J hn hdim hJ hf (x ∘ τ) =
      normalConfigurationSign Q G f J hn hdim hJ hf x := by
  let (j : κ) := (f j).normalSpaceFiberBundle hn hdim
  let (j : κ) := (f j).normalSpaceVectorBundle hn hdim
  let (j : κ) := VectorBundle.restrictScalars ℝ ℂ G (JN j).Fiber
  have (j : κ) := (f j).contMDiffVectorBundle_normalComplexStructure hn J G (m := ∞) (by simp)
    hdim (hJ j)
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  exact IsRealCauchyRiemannOperator.configurationIncidenceSign_comp_equiv _ _ _ _ _ _ x τ

/-- Permuting the embeddings, and the points with them, does not change the incidence sign of a
family of embeddings. -/
theorem normalConfigurationSign_sigmaCongrLeft {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ)
    {P : Type*} [Finite P] (x : P → Σ j, S (e j)) :
    normalConfigurationSign Q G f J hn hdim hJ hf (fun i ↦ ⟨e (x i).1, (x i).2⟩) =
      normalConfigurationSign Q G (fun j ↦ f (e j)) J hn hdim (fun j ↦ hJ (e j))
        (fun j ↦ hf (e j)) x := by
  let (j : κ) := (f j).normalSpaceFiberBundle hn hdim
  let (j : κ) := (f j).normalSpaceVectorBundle hn hdim
  let (j : κ) := VectorBundle.restrictScalars ℝ ℂ G (JN j).Fiber
  have (j : κ) := (f j).contMDiffVectorBundle_normalComplexStructure hn J G (m := ∞) (by simp)
    hdim (hJ j)
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  exact IsRealCauchyRiemannOperator.configurationIncidenceSign_sigmaCongrLeft _ _ _ _ _ _ e x

omit [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)] in
/-- The incidence sign of a family of embeddings does not depend on the metric. -/
theorem normalConfigurationSign_congr_riemannianBundle
    (g g' : RiemannianBundle (fun y : X ↦ TangentSpace I' y))
    (hg : letI := g; IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y))
    (hg' : letI := g'; IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y))
    {P : Type*} [Finite P] (x : P → Σ j, S j) :
    (letI := g; normalConfigurationSign Q G f J hn hdim hJ hf x) =
      (letI := g'; normalConfigurationSign Q G f J hn hdim hJ hf x) := by
  rw [normalConfigurationSign_eq_prod_fiber, normalConfigurationSign_eq_prod_fiber]
  exact Finset.prod_congr rfl fun j _ ↦
    (f j).normalIncidenceSign_congr_riemannianBundle J hn hdim (hJ j) g g' hg hg' (hf j) _

/-- **The incidence sign of a family through any realization.** For all finite bundle atlases of the
complex normal bundles and every exponent `1 < p < ∞` at which their `W^{1,p}` sections have
continuous representatives, the incidence sign of the family is that of the direct sum of the
realizations `W^{1,p} → Lᵖ` of the normal operators on those atlases. -/
theorem normalConfigurationSign_eq {P : Type*} [Finite P] (x : P → Σ j, S j)
    (A : letI (j : κ) := (f j).normalSpaceFiberBundle hn hdim
      letI (j : κ) := (f j).normalSpaceVectorBundle hn hdim
      ∀ j, FiniteBundleAtlas ℂ (S j) G (JN j).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : letI (j : κ) := (f j).normalSpaceFiberBundle hn hdim
      letI (j : κ) := (f j).normalSpaceVectorBundle hn hdim
      letI (j : κ) := VectorBundle.restrictScalars ℝ ℂ G (JN j).Fiber
      ∀ j, SobolevSection.HasContinuousRepresentatives (A j) volume p 1) :
    letI (j : κ) := (f j).normalSpaceFiberBundle hn hdim
    letI (j : κ) := (f j).normalSpaceVectorBundle hn hdim
    letI (j : κ) := VectorBundle.restrictScalars ℝ ℂ G (JN j).Fiber
    haveI (j : κ) := (f j).contMDiffVectorBundle_normalComplexStructure hn J G (m := ∞) (by simp)
      hdim (hJ j)
    normalConfigurationSign Q G f J hn hdim hJ hf x =
      IsRealCauchyRiemannOperator.configurationIncidenceSign
        (F := fun _ ↦ G) (V := fun j ↦ (JN j).Fiber) A
        (D := fun j ↦
          (f j).normalCauchyRiemannOperator Q hn (ofComplexManifold ℂ (S j)) J hdim (hJ j))
        (fun j ↦ isRealCauchyRiemannOperator_normalCauchyRiemannOperator Q G (by simp) hdim (hf j))
        (fun j ↦ (f j).contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator J hn hdim (hJ j)
          (hf j)) hp hp_top hc x := by
  let (j : κ) := (f j).normalSpaceFiberBundle hn hdim
  let (j : κ) := (f j).normalSpaceVectorBundle hn hdim
  let (j : κ) := VectorBundle.restrictScalars ℝ ℂ G (JN j).Fiber
  have (j : κ) := (f j).contMDiffVectorBundle_normalComplexStructure hn J G (m := ∞) (by simp)
    hdim (hJ j)
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  exact IsRealCauchyRiemannOperator.configurationIncidenceSign_eq_of_atlas_of_exponent _ _ _ _ _ _
    _ _ _ _ x

end TauCeti.SmoothEmbedding
