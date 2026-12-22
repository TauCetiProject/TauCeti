/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Seamed.Grading
public import TauCeti.Geometry.Symplectic.Floer.Seamed.Reflection

/-!
# Reflection of the grading on the reference-cylinder covers of seamed paths

Let `φ` be a diffeomorphism of a manifold `M` preserving a nondegenerate two-form `σ`. Reversing
time, `t ↦ 1 - t`, turns `φ⁻¹`-seamed paths into `φ`-seamed paths, smooth reference cylinders
`u` from `γ` to `γ₀` into reference cylinders `u∨ (s, t) = u (s, 1 - t)` from `γ⁻` to `γ₀⁻`
(`TauCeti.Floer.IsSmoothReferenceCylinder.reflect`), and points `e` of the reference-cylinder
cover of `γ₀` into points `R e` of the reference-cylinder cover of `γ₀⁻`
(`TauCeti.Floer.referenceCylinderCoverSymm`). The action changes sign under this reversal
(`IsSmoothReferenceCylinder.referenceCylinderCoverAction_reflect_referenceCylinderCoverSymm`). This
file shows that so does the Conley–Zehnder index, and with it the grading of the Floer complex.

**The data of the reversed side.** The index of `φ⁻¹`-seamed paths is read through a seam map
`D x : T_x M ≃ T_(φ⁻¹ x) M` preserving `σ`, such as `dφ⁻¹`, a seamed frame `φ₀` along `γ₀`, and a
family `Φ` of linear maps along `γ` preserving `σ`, such as the linearized flow of a Hamiltonian
`H` along a seamed orbit. On the reversed side these are a seam map `D'` of `φ` inverting `D`,
`D' (φ⁻¹ x) ∘ D x = id`, such as `dφ`, the reversed frame `t ↦ φ₀ (1 - t)`, and a family `Φ'` with
`Φ'(t) ∘ Φ(1) = Φ(1 - t)`, which is the linearized flow of the reflected Hamiltonian
`H∨ (t, x) = -H (1 - t) x` along the reversed orbit when `Φ` starts at the identity.

**The reflection law.** The index of `Φ'` through `u∨` is minus the index of `Φ` through `u`
(`TauCeti.Floer.IsSmoothReferenceCylinder.conleyZehnderIndex_reflect`), by the reflection identity
for seamed cylinders
(`TauCeti.IsSmoothSeamedCylinder.conleyZehnderIndex_comp_prodMap_id_one_sub`). Reversal negates
the class of the period group by which a point of a fibre differs from the point of the reference
cylinder (`IsSmoothReferenceCylinder.coe_referenceCylinderCoverSymm_vsub_reflect`), so the recapped
index changes sign on the covers
(`IsSmoothReferenceCylinder.recappedConleyZehnderIndex_reflect_referenceCylinderCoverSymm`):

`CZ_{H∨}(R e) = -CZ_H(e)`.

At a nondegenerate seamed orbit the recapped index is an integer, and the grading changes sign as
well (`IsSmoothReferenceCylinder.recappedGrading_reflect_referenceCylinderCoverSymm`). This is
compatible with the recapping laws: translating `e` by a class `g` of the period group raises
`CZ_H(e)` by `2 g.2`, while it translates `R e` by `-g`, which lowers `CZ_{H∨}(R e)` by `2 g.2`.

The second transgression `Ic'` of the reversed side is an arbitrary homomorphism reading `Ic`
through the homeomorphism `Y_(φ⁻¹) ≃ₜ Y_φ` of mapping tori (the hypothesis `hc`), as in
`TauCeti.Floer.referenceCylinderCoverSymm`.

## Main results

* `TauCeti.Floer.IsSmoothReferenceCylinder.conleyZehnderIndex_reflect`: the reflected reference
  cylinder has the opposite Conley–Zehnder index.
* `IsSmoothReferenceCylinder.recappedConleyZehnderIndex_reflect_referenceCylinderCoverSymm`:
  reversal negates the recapped index on the reference-cylinder covers.
* `IsSmoothReferenceCylinder.recappedGrading_reflect_referenceCylinderCoverSymm`: at a
  nondegenerate seamed orbit, reversal negates the grading.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611.
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. **3** (2005), 221–311, §3.1 (the covers of the space of sections of the
  mapping torus and their grading).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999, Lecture 2 (the Conley–Zehnder index and its change under reversal
  of time).
-/

public section

noncomputable section

open Set Function AlgebraicTopology TauCeti.UniversalCover TauCeti.SmoothTwoForm
open scoped Manifold ContDiff

namespace TauCeti.Floer

namespace IsSmoothReferenceCylinder

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} (h : σ.IsNondegenerate)
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω₀ : SymplecticForm W} {γ γ₀ : SeamedPath φ.toHomeomorph.symm} {u : ℝ × ℝ → M}
  {D : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I (φ.symm x)}
  (hD : Continuous fun v : TangentBundle I M ↦
    (⟨φ.symm v.proj, D v.proj v.snd⟩ : TangentBundle I M))
  (hDσ : ∀ x v w, σ.eval₂ (φ.symm x) (D x v) (D x w) = σ.eval₂ x v w)
  {φ₀ : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace I (γ₀.val t)}
  (hφ₀ : IsSymplecticFrame σ ω₀ (fun t : unitInterval ↦ γ₀.val t) φ₀)
  (hφ₀₁ : ∀ v, φ₀ 1 v = D (γ₀.val 0) (φ₀ 0 v))
  {Φ : ∀ t : unitInterval, TangentSpace I (γ.val 0) ≃L[ℝ] TangentSpace I (γ.val t)}
  (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ.val 0) ↦
    (⟨γ.val q.1, Φ q.1 q.2⟩ : TangentBundle I M))
  (hΦσ : ∀ (t : unitInterval) a b, σ.eval₂ (γ.val t) (Φ t a) (Φ t b) = σ.eval₂ (γ.val 0) a b)
  (hΦ₀ : ∀ v, Φ 0 v = v)
  {D' : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I (φ x)}
  (hD' : Continuous fun v : TangentBundle I M ↦ (⟨φ v.proj, D' v.proj v.snd⟩ : TangentBundle I M))
  (hD'σ : ∀ x v w, σ.eval₂ (φ x) (D' x v) (D' x w) = σ.eval₂ x v w)
  (hD'D : ∀ x v, D' (φ.symm x) (D x v) = v)
  (hφ₀' : IsSymplecticFrame σ ω₀
    (fun t : unitInterval ↦ (SeamedPath.symmHomeomorph φ.toHomeomorph.symm γ₀).val t)
    fun t ↦ φ₀ (unitInterval.symm t))
  (hφ₀₁' : ∀ v, φ₀ (unitInterval.symm 1) v =
    D' ((SeamedPath.symmHomeomorph φ.toHomeomorph.symm γ₀).val 0) (φ₀ (unitInterval.symm 0) v))
  {Φ' : ∀ t : unitInterval,
    TangentSpace I ((SeamedPath.symmHomeomorph φ.toHomeomorph.symm γ).val 0) ≃L[ℝ]
      TangentSpace I ((SeamedPath.symmHomeomorph φ.toHomeomorph.symm γ).val t)}
  (hΦ' : Continuous fun q : unitInterval ×
      TangentSpace I ((SeamedPath.symmHomeomorph φ.toHomeomorph.symm γ).val 0) ↦
    (⟨(SeamedPath.symmHomeomorph φ.toHomeomorph.symm γ).val q.1, Φ' q.1 q.2⟩ :
      TangentBundle I M))
  (hΦ'σ : ∀ (t : unitInterval) a b,
    σ.eval₂ ((SeamedPath.symmHomeomorph φ.toHomeomorph.symm γ).val t) (Φ' t a) (Φ' t b) =
      σ.eval₂ ((SeamedPath.symmHomeomorph φ.toHomeomorph.symm γ).val 0) a b)
  (hΦ'Φ : ∀ t v, Φ' t (Φ 1 v) = Φ (unitInterval.symm t) v)

/-! ### The index through the reflected reference cylinder -/

include hΦ₀ hD'D hΦ'Φ in
/-- **The reflection law for reference cylinders.** Let `u` be a smooth reference cylinder from the
`φ⁻¹`-seamed path `γ` to `γ₀`, and `Φ` a family of linear maps along `γ` preserving `σ` which starts
at the identity, such as the linearized flow of `H` along a seamed orbit. The reflected cylinder
`u∨ (s, t) = u (s, 1 - t)` from the reversed `φ`-seamed path `γ⁻` to `γ₀⁻`, graded by a seam map
`D'` inverting `D` and the reversed frame `t ↦ φ₀ (1 - t)`, gives a family `Φ'` with
`Φ'(t) ∘ Φ(1) = Φ(1 - t)`, such as the linearized flow of `H∨` along the reversed orbit, the
opposite Conley–Zehnder index. -/
theorem conleyZehnderIndex_reflect (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u) :
    hu.reflect.conleyZehnderIndex (φ := φ.symm) h hD' hD'σ hφ₀' hφ₀₁' hΦ' hΦ'σ =
      -hu.conleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ := by
  refine (conleyZehnderIndex_def (φ := φ.symm) h hD' hD'σ hφ₀' hφ₀₁' hΦ' hΦ'σ hu.reflect).trans ?_
  rw [conleyZehnderIndex_def]
  exact hu.isSmoothSeamedCylinder.conleyZehnderIndex_comp_prodMap_id_one_sub h hD hDσ _ _ _ _ hΦ₀
    (fun x ↦ φ.apply_symm_apply x) hD' hD'σ hD'D _ _ _ _ hΦ'Φ

/-! ### The recapped index and the grading on the covers -/

variable
  {Iω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ.toHomeomorph.symm)) →+ ℝ}
  {Ic : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ.toHomeomorph.symm)) →+ ℤ}
  {Iω' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ.symm.toHomeomorph.symm)) →+ ℝ}
  {Ic' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (MappingTorus φ.symm.toHomeomorph.symm)) →+ ℤ}
  (hω : ∀ A, Iω' (ContinuousMap.singularHomologyMap ℤ 2
    (MappingTorus.symmHomeomorph φ.toHomeomorph.symm).toContinuousMap A) = Iω A)
  (hc : ∀ A, Ic' (ContinuousMap.singularHomologyMap ℤ 2
    (MappingTorus.symmHomeomorph φ.toHomeomorph.symm).toContinuousMap A) = Ic A)
  [LocallyPathConnectedSpace (pathComponent γ₀)]
  [SemilocallySimplyConnectedSpace (pathComponent γ₀)]
  [LocallyPathConnectedSpace (pathComponent (X := SeamedPath φ.symm.toHomeomorph.symm)
    (SeamedPath.symmHomeomorph φ.toHomeomorph.symm γ₀))]
  [SemilocallySimplyConnectedSpace (pathComponent (X := SeamedPath φ.symm.toHomeomorph.symm)
    (SeamedPath.symmHomeomorph φ.toHomeomorph.symm γ₀))]

include hΦ₀ hD'D hΦ'Φ in
/-- **Reversal negates the recapped Conley–Zehnder index on the reference-cylinder covers.** For a
point `e` of the reference-cylinder cover over `γ`, its reversal `R e` lies over the reversed path
`γ⁻`, and its index recapped from the reflected cylinder, for the reversed data `D'`, `φ₀ (1 - ·)`
and `Φ'`, is minus the index of `e` recapped from `u`: `CZ_{H∨}(R e) = -CZ_H(e)`. -/
theorem recappedConleyZehnderIndex_reflect_referenceCylinderCoverSymm
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) :
    hu.reflect.recappedConleyZehnderIndex (φ := φ.symm) h hD' hD'σ hφ₀' hφ₀₁' hΦ' hΦ'σ Iω' Ic'
        ⟨referenceCylinderCoverSymm γ₀ hω hc e,
          -- Elaborated by `exact` against the expected type, as in
          -- `referenceCylinderCoverAction_reflect_referenceCylinderCoverSymm`: the fibres of the
          -- `φ⁻¹⁻¹`-seamed and the `φ`-seamed paths agree only up to unfolding `Diffeomorph.symm`.
          by exact referenceCylinderCoverSymm_mem_fiber Iω Ic hω hc hu e⟩ =
      -hu.recappedConleyZehnderIndex h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e := by
  -- The instances on the path component of the reversed path, read in the space of
  -- `φ⁻¹⁻¹`-seamed paths, where `TauCeti.Floer.referenceCylinderCoverSymm` lives.
  have : LocallyPathConnectedSpace
      (pathComponent (SeamedPath.symmHomeomorph φ.toHomeomorph.symm γ₀)) := ‹_›
  have : SemilocallySimplyConnectedSpace
      (pathComponent (SeamedPath.symmHomeomorph φ.toHomeomorph.symm γ₀)) := ‹_›
  refine (recappedConleyZehnderIndex_def (φ := φ.symm) h hD' hD'σ hφ₀' hφ₀₁' hΦ' hΦ'σ Iω' Ic'
    hu.reflect _).trans ?_
  -- The difference in the definition is the one of
  -- `coe_referenceCylinderCoverSymm_vsub_reflect`, read in the space of `φ⁻¹⁻¹`-seamed paths,
  -- which is the space of `φ`-seamed paths only up to unfolding `Diffeomorph.symm`; `erw` matches
  -- the two.
  erw [coe_referenceCylinderCoverSymm_vsub_reflect Iω Ic hω hc hu e]
  rw [conleyZehnderIndex_reflect h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ hΦ₀ hD' hD'σ hD'D hφ₀' hφ₀₁' hΦ' hΦ'σ
    hΦ'Φ hu, recappedConleyZehnderIndex_def, Prod.snd_neg, Int.cast_neg]
  ring

include hΦ₀ hD'D hΦ'Φ in
/-- **Reversal negates the grading at a nondegenerate seamed orbit.** If `Φ` starts at the identity
and `Φ(1)` agrees with the seam map `D (γ 0)` on no nonzero vector, as the linearized flow along a
nondegenerate seamed orbit does, the grading of the reversal `R e` of a point `e` of the
reference-cylinder cover over `γ`, through the reflected cylinder and the reversed data, is minus
the grading of `e`. -/
theorem recappedGrading_reflect_referenceCylinderCoverSymm
    (hu : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ u)
    (hΦ₁ : ∀ v, Φ 1 v = D (γ.val 0) v → v = 0)
    (e : referenceCylinderCoverProj γ₀ Iω Ic ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) :
    hu.reflect.recappedGrading (φ := φ.symm) h hD' hD'σ hφ₀' hφ₀₁' hΦ' hΦ'σ Iω' Ic'
        ⟨referenceCylinderCoverSymm γ₀ hω hc e,
          by exact referenceCylinderCoverSymm_mem_fiber Iω Ic hω hc hu e⟩ =
      -hu.recappedGrading h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic e := by
  obtain ⟨k, hk⟩ :=
    hu.exists_int_recappedConleyZehnderIndex_eq h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ Iω Ic hΦ₀ hΦ₁ e
  refine (recappedGrading_def (φ := φ.symm) h hD' hD'σ hφ₀' hφ₀₁' hΦ' hΦ'σ Iω' Ic' hu.reflect
    _).trans ?_
  rw [recappedGrading_def,
    recappedConleyZehnderIndex_reflect_referenceCylinderCoverSymm h hD hDσ hφ₀ hφ₀₁ hΦ hΦσ hΦ₀
      hD' hD'σ hD'D hφ₀' hφ₀₁' hΦ' hΦ'σ hΦ'Φ hω hc hu e, hk,
    ← Int.cast_neg, round_intCast, round_intCast]

end IsSmoothReferenceCylinder

end TauCeti.Floer
