/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.SimplexLifts
public import TauCeti.AlgebraicTopology.Cohomology.SimplicialSpace.Cup
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Cup

/-!
# Cup products on the cohomology of the fibres of a Serre fibration

Let `p : E ⟶ B` be a Serre fibration. The cohomology of its fibres forms a local system
`b ↦ H^q(p⁻¹(b); M)` on `B` (`TauCeti.TopCat.serreFiberCohomologyLocalSystem`). Transport along a
path is induced by maps of spaces, the inclusions of two fibres in the pullback of `p` along the
path, so it commutes with cup products
(`TauCeti.TopCat.fiberCohomologyTransport_singularCup`). The cup
products of the fibres are therefore a pairing of local systems

`H^q(F; M) ⊗ H^{q'}(F; N) ⟶ H^{q + q'}(F; P)`
(`TauCeti.TopCat.serreFiberCohomologyLocalSystemCup`),

and give a cup product with local coefficients
`Hˢ(B; H^q(F; M)) × H^{s'}(B; H^{q'}(F; N)) ⟶ H^{s + s'}(B; H^{q + q'}(F; P))`.

This cup product is compared with the cohomology of the simplicial space of lifts of singular
simplices. The isomorphism `TauCeti.TopCat.cohomologyIsoSimplexLifts` from `Hˢ(B; H^q(F; M))` to the
cohomology of the cosimplicial module `s ↦ H^q(simplexLifts p s; M)` carries it to the product
induced by the cup products of the spaces `simplexLifts p s`
(`TauCeti.TopCat.cohomologyIsoSimplexLifts_hom_cup`). This holds because the value of a cochain at a
singular simplex `σ` is restricted to the lifts of `σ` along a map of spaces, evaluation at the
initial vertex.

The rings and the spaces lie in one universe, as the cup product with local coefficients uses the
tensor product of modules in a single universe.

## Main definitions and results

* `TauCeti.TopCat.fiberCohomologyTransport_singularCup`: transport along a path is multiplicative.
* `TauCeti.TopCat.serreFiberCohomologyLocalSystemCup`: the cup product of the cohomology of the
  fibres, as a pairing of local systems.
* `TauCeti.TopCat.cochainsToSimplexLiftsCohomology_cochainsCupPairing`: the comparison of cochains
  of the base with the cohomology of the spaces of lifts is multiplicative.
* `TauCeti.TopCat.cohomologyIsoSimplexLifts_hom_cup`: so is the isomorphism it induces on
  cohomology.

## References

* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178.
* J.-P. Serre, *Homologie singulière des espaces fibrés*, Ann. of Math. 54 (1951), 425–505,
  Chapter II.
* A. Hatcher, *Spectral Sequences in Algebraic Topology*, Chapter 1, the multiplicative structure
  of the cohomological Serre spectral sequence after Theorem 1.14.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Opposite MonoidalCategory
  TauCeti.LocalCoefficientSystem

open scoped TensorProduct

universe u

namespace TauCeti.TopCat

variable {E B : TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p) {A : Type u} [CommRing A]
  (k : Type u) [CommRing k] [Linear k (ModuleCat.{u} A)] [MonoidalLinear k (ModuleCat.{u} A)]
  {R S T M N P : ModuleCat.{u} A} (v : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P) (q q' q'' : ℕ)
  (hq : q + q' = q'')

/-- **Transport over a contractible parameter space is multiplicative**: transport between the
cohomology of two fibres through the pullback along `g : K ⟶ B` carries cup products to cup
products. -/
theorem pullbackFiberCohomologyTransport_singularCup {K : _root_.TopCat.{u}} [ContractibleSpace K]
    (g : K ⟶ B) {t₀ t₁ : K} {b₀ b₁ : B} (h₀ : g t₀ = b₀) (h₁ : g t₁ = b₁)
    (α : (p.fiber b₀).singularCohomology R k M q) (β : (p.fiber b₀).singularCohomology S k N q') :
    pullbackFiberCohomologyTransport hp T k P q'' g h₀ h₁
        ((p.fiber b₀).singularCup k v μ q q' q'' hq α β) =
      (p.fiber b₁).singularCup k v μ q q' q'' hq
        (pullbackFiberCohomologyTransport hp R k M q g h₀ h₁ α)
        (pullbackFiberCohomologyTransport hp S k N q' g h₀ h₁ β) := by
  have := isIso_singularCohomologyMap_pullbackFiberι hp R k M q g h₀
  have := isIso_singularCohomologyMap_pullbackFiberι hp S k N q' g h₀
  obtain ⟨α, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective
    (_root_.TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (p.pullbackFiberι g h₀) q)).1 inferInstance).2 α
  obtain ⟨β, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective
    (_root_.TopCat.singularCohomologyMap (R := S) (k := k) (M := N)
      (p.pullbackFiberι g h₀) q')).1 inferInstance).2 β
  have e {R M : ModuleCat.{u} A} (n : ℕ) (x) := ConcreteCategory.congr_hom
    (singularCohomologyMap_pullbackFiberι_comp_pullbackFiberCohomologyTransport hp R k M n g
      h₀ h₁) x
  simp only [ConcreteCategory.comp_apply] at e
  rw [_root_.TopCat.singularCup_naturality, e, e, e, _root_.TopCat.singularCup_naturality]

/-- **Transport along a path is multiplicative**: transport on the cohomology of the fibres carries
cup products to cup products. -/
theorem fiberCohomologyTransport_singularCup {b₀ b₁ : B} (γ : Path b₀ b₁)
    (α : (p.fiber b₀).singularCohomology R k M q) (β : (p.fiber b₀).singularCohomology S k N q') :
    fiberCohomologyTransport hp T k P q'' γ ((p.fiber b₀).singularCup k v μ q q' q'' hq α β) =
      (p.fiber b₁).singularCup k v μ q q' q'' hq (fiberCohomologyTransport hp R k M q γ α)
        (fiberCohomologyTransport hp S k N q' γ β) := by
  simp only [fiberCohomologyTransport_eq_pullbackFiberCohomologyTransport]
  exact pullbackFiberCohomologyTransport_singularCup hp k v μ q q' q'' hq _ _ _ α β

/-- **The cup product of the cohomology of the fibres**, as a pairing
`H^q(F; M) ⊗ H^{q'}(F; N) ⟶ H^{q''}(F; P)` of local systems on the base, for `q + q' = q''`. -/
def serreFiberCohomologyLocalSystemCup :
    serreFiberCohomologyLocalSystem hp R k M q ⊗ serreFiberCohomologyLocalSystem hp S k N q' ⟶
      serreFiberCohomologyLocalSystem hp T k P q'' where
  app b := ((serreFiberCohomologyLocalSystemObjIso hp R k M q b).hom ⊗ₘ
      (serreFiberCohomologyLocalSystemObjIso hp S k N q' b).hom) ≫
    ModuleCat.ofHom (TensorProduct.lift ((p.fiber b.as).singularCup k v μ q q' q'' hq)) ≫
      (serreFiberCohomologyLocalSystemObjIso hp T k P q'' b).inv
  naturality {b₀ b₁} f := by
    induction f using Path.Homotopic.Quotient.ind with | mk γ =>
    refine ModuleCat.MonoidalCategory.tensor_ext fun α β ↦ ?_
    rw [Monoidal.tensorObj_map]
    simp only [serreFiberCohomologyLocalSystem_map_mk, Category.assoc, Iso.inv_hom_id_assoc,
      tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Category.comp_id, ModuleCat.hom_comp,
      LinearMap.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.hom_ofHom]
    rw [TensorProduct.lift.tmul]
    exact congrArg _ (fiberCohomologyTransport_singularCup hp k v μ q q' q'' hq γ _ _).symm

/-- On the fibre over `b`, the pairing is the cup product of the cohomology of the fibre. -/
lemma serreFiberCohomologyLocalSystemObjIso_hom_cup_app_tmul (b : FundamentalGroupoid B)
    (x : (serreFiberCohomologyLocalSystem hp R k M q).obj b)
    (y : (serreFiberCohomologyLocalSystem hp S k N q').obj b) :
    (serreFiberCohomologyLocalSystemObjIso hp T k P q'' b).hom
        (((serreFiberCohomologyLocalSystemCup hp k v μ q q' q'' hq).app b).hom (x ⊗ₜ[k] y)) =
      (p.fiber b.as).singularCup k v μ q q' q'' hq
        ((serreFiberCohomologyLocalSystemObjIso hp R k M q b).hom x)
        ((serreFiberCohomologyLocalSystemObjIso hp S k N q' b).hom y) := by
  simp only [serreFiberCohomologyLocalSystemCup, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_ofHom, Monoidal.tensorObj_obj]
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul, TensorProduct.lift.tmul]
  exact Iso.inv_hom_id_apply _ _

/-- **Restriction to the lifts of a singular simplex is multiplicative**: pulling back along
evaluation at the initial vertex carries the pairing of the local systems of fibre cohomology to the
cup product of the space of lifts. -/
theorem initialVertexRestriction_cup_app_tmul {n : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj B).obj n)
    (x : (serreFiberCohomologyLocalSystem hp R k M q).obj (initialVertex σ))
    (y : (serreFiberCohomologyLocalSystem hp S k N q').obj (initialVertex σ)) :
    initialVertexRestriction hp T k P q'' σ
        (((serreFiberCohomologyLocalSystemCup hp k v μ q q' q'' hq).app (initialVertex σ)).hom
          (x ⊗ₜ[k] y)) =
      (p.liftsOfSimplex σ).singularCup k v μ q q' q'' hq
        (initialVertexRestriction hp R k M q σ x) (initialVertexRestriction hp S k N q' σ y) := by
  simp only [initialVertexRestriction_def, ConcreteCategory.comp_apply]
  rw [_root_.TopCat.singularCup_naturality]
  exact congrArg _
    (serreFiberCohomologyLocalSystemObjIso_hom_cup_app_tmul hp k v μ q q' q'' hq _ x y)

/-- **The comparison of cochains with the cohomology of lifts is multiplicative**: it carries the
degreewise pairing of cochains with values in the cohomology of the fibres to the cup product of the
spaces `simplexLifts p n`. -/
theorem cochainsToSimplexLiftsCohomology_cochainsCupPairing (n : SimplexCategory)
    (a : (cochains (serreFiberCohomologyLocalSystem hp R k M q)).obj n)
    (b : (cochains (serreFiberCohomologyLocalSystem hp S k N q')).obj n) :
    ((cochainsToSimplexLiftsCohomology hp T k P q'').app n).hom
        (((cochainsCupPairing.{u, u}
          (serreFiberCohomologyLocalSystemCup hp k v μ q q' q'' hq)).μ n).hom (a ⊗ₜ[k] b)) =
      ((p.simplexLifts.singularCohomologyCupPairing k v μ q q' q'' hq).μ n).hom
        (((cochainsToSimplexLiftsCohomology hp R k M q).app n).hom a ⊗ₜ[k]
          ((cochainsToSimplexLiftsCohomology hp S k N q').app n).hom b) := by
  simp only [cochainsToSimplexLiftsCohomology_app]
  refine Concrete.isLimit_ext _ (p.isLimitFanSimplexLiftsCohomology T k P q'' n) _ _ fun ⟨σ⟩ ↦ ?_
  refine (singularCohomologyMap_simplexLiftsι_cochainsToSimplexLiftsCohomologyApp hp T k P q'' σ
    _).trans ?_
  rw [cochainsEval_cochainsCupPairing_μ_tmul, initialVertexRestriction_cup_app_tmul]
  refine (congrArg₂ (fun x y ↦ (p.liftsOfSimplex σ).singularCup k v μ q q' q'' hq x y)
    (singularCohomologyMap_simplexLiftsι_cochainsToSimplexLiftsCohomologyApp hp R k M q σ a)
    (singularCohomologyMap_simplexLiftsι_cochainsToSimplexLiftsCohomologyApp hp S k N q' σ
      b)).symm.trans ?_
  refine (_root_.TopCat.singularCup_naturality (p.simplexLiftsι σ) k v μ q q' q'' hq _ _).trans ?_
  exact congrArg _ (p.simplexLifts.singularCohomologyCupPairing_μ_tmul k v μ q q' q'' hq n _ _).symm

/-- **The identification of the cohomology of the columns is multiplicative**: the isomorphism
`Hˢ(B; H^q(F; M)) ≅ Hˢ(s ↦ H^q(simplexLifts p s; M))` carries the cup product with local
coefficients to the product induced by the cup products of the spaces of lifts. -/
theorem cohomologyIsoSimplexLifts_hom_cup (s s' s'' : ℕ) (hs : s + s' = s'')
    (α : cohomology (serreFiberCohomologyLocalSystem hp R k M q) s)
    (β : cohomology (serreFiberCohomologyLocalSystem hp S k N q') s') :
    (cohomologyIsoSimplexLifts hp T k P q'' s'').hom
        (cup.{u, u} (serreFiberCohomologyLocalSystemCup hp k v μ q q' q'' hq) s s' s'' hs α β) =
      TauCeti.CochainComplex.moduleCatHomologyMap₂
        (p.simplexLifts.singularCohomologyCupPairing k v μ q q' q'' hq).cupBilin
        (p.simplexLifts.singularCohomologyCupPairing k v μ q q' q'' hq).d_cupBilin s s' s'' hs
        ((cohomologyIsoSimplexLifts hp R k M q s).hom α)
        ((cohomologyIsoSimplexLifts hp S k N q' s').hom β) := by
  rw [cup_eq_moduleCatHomologyMap₂, cohomologyIsoSimplexLifts_hom, cohomologyIsoSimplexLifts_hom,
    cohomologyIsoSimplexLifts_hom]
  refine TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂ _ _ _ _ _ _ _
    (fun s s' s'' hs a b ↦ ?_) s s' s'' hs α β
  exact (congrArg _ (eqToHom_cochainComplex_eq_f_cupCochain _ s s' s'' hs a b)).trans
    ((cochainsCupPairing.{u, u} _).cupBilin_naturality _ _ _ _
      (cochainsToSimplexLiftsCohomology_cochainsCupPairing hp k v μ q q' q'' hq) s s' s'' hs _ _)

end TauCeti.TopCat
