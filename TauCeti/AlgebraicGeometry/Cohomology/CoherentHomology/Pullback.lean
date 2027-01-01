/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.CoherentHomology.Pushforward
public import TauCeti.AlgebraicGeometry.Cohomology.Trace
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels

/-!
# Finite étale pullback on coherent homology

Let `O` be a commutative ring with fraction field `K` and let `f : Y ⟶ X` be a finite étale
morphism of schemes over `Spec O`. More precisely, `f` is finite, flat and locally of finite
presentation, so that it has a trace on cohomology, and its cotangent map
`f^* Ω_{X/O} ⟶ Ω_{Y/O}` is an isomorphism; all of this holds for a finite étale `f`. For a
finitely presented sheaf of modules `G` on `X`, `a ∈ O` and `i : ℕ`, this file constructs the
`O`-linear *pullback*
`f^* : H_i(X, G ⊗ O/(a)) → H_i(Y, f^* G ⊗ O/(a))`
on the coherent homology `AlgebraicGeometry.Scheme.Modules.CoherentHomology`.

Coherent homology is the Matlis dual of the cohomology of the Serre-dual coefficient
`Hom(G, Ωᵈ) ⊗ O/(a)`, and the pullback is the Matlis dual of the trace on that cohomology. Under
the hypotheses above, the comparison
`f^* (Hom(G, Ωᵈ_{X/O}) ⊗ O/(a)) ⟶ Hom(f^* G, Ωᵈ_{Y/O}) ⊗ O/(a)` used by the pushforward
`CoherentHomology.pushforward` is an isomorphism: flat pullback commutes with internal Hom out of
a finitely presented module, and the pullback of differential forms is an isomorphism when the
cotangent map is (`CoherentHomology.isIso_dualCoefficientPullbackHom`). Reading a class through
the inverse of this isomorphism and applying the trace `Hⁱ(Y, f^* M) → Hⁱ(X, M)` of
`AlgebraicGeometry.Scheme.Hom.cohomologyTrace` gives the trace
`Hⁱ(Y, Hom(f^* G, Ωᵈ) ⊗ O/(a)) → Hⁱ(X, Hom(G, Ωᵈ) ⊗ O/(a))` on Serre-dual coefficients.

By construction the pullback on homology and the trace on cohomology are adjoint under the
evaluation pairing, `⟨f^* λ, x⟩ = ⟨λ, Tr x⟩`, just as the pushforward is adjoint to the pullback on
cohomology. The pullback is natural in `G`, and under the identification of coherent homology with
`O/(a)`-linear duals it is precomposition with the trace. The composite `f_* ∘ f^*` is the Matlis
dual of the composite `Tr_f ∘ f^*` on the cohomology of the Serre-dual coefficient on `X`.

## Main definitions

* `CoherentHomology.dualCoefficientTrace`: the trace
  `Hⁱ(Y, Hom(f^* G, Ωᵈ) ⊗ O/(a)) →ₗ[O] Hⁱ(X, Hom(G, Ωᵈ) ⊗ O/(a))`.
* `CoherentHomology.pullback`: the pullback `H_i(X, G ⊗ O/(a)) →ₗ[O] H_i(Y, f^* G ⊗ O/(a))`.

## Main results

* `CoherentHomology.pullback_apply`: pullback and trace are adjoint under evaluation.
* `CoherentHomology.pullback_comp_map`: the pullback is natural in the coefficient.
* `CoherentHomology.equivDual_pullback`: for `a ≠ 0`, under the identification of coherent
  homology with the `O/(a)`-linear dual, the pullback is precomposition with the trace.
* `CoherentHomology.pushforward_pullback_apply`: `⟨f_* f^* λ, x⟩ = ⟨λ, Tr (f^* x)⟩`.

## References

* [F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*,
  Invent. Math. 211 (2018)], Section 7.2, pp. 395–396.
* [F. Calegari and D. Geraghty, *Minimal modularity lifting for non-regular symplectic
  representations*, Duke Math. J. 169 (2020)], Section 7.2, p. 51 of the author manuscript.
-/

public section

noncomputable section

open CategoryTheory MonoidalClosed AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules.CoherentHomology

universe u v

variable {O : Type u} [CommRing O] {X Y : Scheme.{u}} [X.Over (Spec (.of O))]
  [Y.Over (Spec (.of O))] (d : ℕ)

section Trace

variable (f : Y ⟶ X) [f.IsOver (Spec (.of O))] [IsFinite f] [Flat f]
  [LocallyOfFinitePresentation f] [IsIso (cotangentMap O f)]

/-- The **trace on the cohomology of Serre-dual coefficients** along a finite flat morphism
`f : Y ⟶ X` of finite presentation over `Spec O` whose cotangent map is an isomorphism (for
instance a finite étale one): the `O`-linear map
`Hⁱ(Y, Hom(f^* G, Ωᵈ_{Y/O}) ⊗ O/(a)) → Hⁱ(X, Hom(G, Ωᵈ_{X/O}) ⊗ O/(a))` given by the inverse of
the isomorphism `dualCoefficientPullbackHom` followed by the trace `Hⁱ(Y, f^* M) → Hⁱ(X, M)`. -/
def dualCoefficientTrace (G : X.Modules) [G.IsFinitePresentation] (a : O) (i : ℕ) :
    Cohomology (((ihom ((Scheme.Modules.pullback f).obj G)).obj
        (differentialForms O (Y ↘ Spec (.of O)) d)).scalarQuotient
      (baseRingToGlobalSections O Y a)) i →ₗ[O]
      Cohomology (((ihom G).obj (differentialForms O (X ↘ Spec (.of O)) d)).scalarQuotient
        (baseRingToGlobalSections O X a)) i :=
  f.cohomologyTraceBaseLinear O _ i ∘ₗ
    cohomologyMapBaseLinear O Y (inv (dualCoefficientPullbackHom d f G a)) i

/-- `dualCoefficientTrace` is the inverse of `dualCoefficientPullbackHom` on cohomology followed by
the trace. -/
theorem dualCoefficientTrace_apply (G : X.Modules) [G.IsFinitePresentation] (a : O) (i : ℕ) (x) :
    dualCoefficientTrace d f G a i x =
      f.cohomologyTrace _ i (cohomologyMap (inv (dualCoefficientPullbackHom d f G a)) i x) := by
  simp [dualCoefficientTrace]

/-- **The trace of a pulled-back class.** For a class `x` on `X`, the trace of its pullback
`dualCoefficientPullback x` to `Y` is the trace `Tr_f (f^* x)` on cohomology of its pullback with
coefficients `f^* (Hom(G, Ωᵈ_{X/O}) ⊗ O/(a))`. -/
@[simp]
theorem dualCoefficientTrace_dualCoefficientPullback (G : X.Modules) [G.IsFinitePresentation]
    (a : O) (i : ℕ) (x) :
    dualCoefficientTrace d f G a i (dualCoefficientPullback d f G a i x) =
      f.cohomologyTrace _ i (f.cohomologyPullback _ i x) := by
  rw [dualCoefficientTrace_apply, dualCoefficientPullback_apply]
  simp only [← coe_cohomologyMapBaseLinear O, ← LinearMap.comp_apply,
    ← cohomologyMapBaseLinear_comp, IsIso.hom_inv_id, cohomologyMapBaseLinear_id,
    LinearMap.id_apply]

/-- The trace on Serre-dual coefficients is natural in the coefficient: for `φ : G ⟶ G'` on `X`,
`Tr (Hⁱ((f^* φ)^∨) x) = Hⁱ(φ^∨) (Tr x)`. -/
theorem dualCoefficientTrace_dualCoefficientMap {G G' : X.Modules} [G.IsFinitePresentation]
    [G'.IsFinitePresentation] (φ : G ⟶ G') (a : O) (i : ℕ) (x) :
    dualCoefficientTrace d f G a i
        (dualCoefficientMap d ((Scheme.Modules.pullback f).map φ) a i x) =
      dualCoefficientMap d φ a i (dualCoefficientTrace d f G' a i x) := by
  -- The inverse comparisons commute with precomposition, by naturality of the comparisons.
  have N : inv (dualCoefficientPullbackHom d f G' a) ≫ (Scheme.Modules.pullback f).map
        (scalarQuotientMap ((pre φ).app (differentialForms O (X ↘ Spec (.of O)) d)) _) =
      scalarQuotientMap
          ((pre ((Scheme.Modules.pullback f).map φ)).app (differentialForms O (Y ↘ Spec (.of O)) d))
          _ ≫ inv (dualCoefficientPullbackHom d f G a) := by
    rw [IsIso.eq_comp_inv, Category.assoc,
      pullback_map_scalarQuotientMap_comp_dualCoefficientPullbackHom, IsIso.inv_hom_id_assoc]
  rw [dualCoefficientTrace_apply, dualCoefficientTrace_apply, dualCoefficientMap_apply,
    dualCoefficientMap_apply, ← f.cohomologyTrace_cohomologyMap]
  simp only [← coe_cohomologyMapBaseLinear O, ← LinearMap.comp_apply,
    ← cohomologyMapBaseLinear_comp, N]

end Trace

section Pullback

variable (K : Type v) [CommRing K] [Algebra O K] (f : Y ⟶ X) [f.IsOver (Spec (.of O))]
  [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] [IsIso (cotangentMap O f)]

/-- The **pullback on coherent homology** along a finite flat morphism `f : Y ⟶ X` of finite
presentation over `Spec O` whose cotangent map is an isomorphism (for instance a finite étale
one): the map `H_i(X, G ⊗ O/(a)) → H_i(Y, f^* G ⊗ O/(a))`, the Matlis dual of
`dualCoefficientTrace`. -/
def pullback (G : X.Modules) [G.IsFinitePresentation] (a : O) (i : ℕ) :
    CoherentHomology O K d G a i →ₗ[O]
      CoherentHomology O K d ((Scheme.Modules.pullback f).obj G) a i :=
  (MatlisDual.map (dualCoefficientTrace d f G a i)).restrictScalars O

/-- **Pullback and trace are adjoint under evaluation**: `⟨f^* λ, x⟩ = ⟨λ, Tr x⟩`. -/
@[simp]
theorem pullback_apply (G : X.Modules) [G.IsFinitePresentation] (a : O) (i : ℕ)
    (l : CoherentHomology O K d G a i) (x) :
    MatlisDual.equivLinearMap _ _ _ (pullback d K f G a i l) x =
      MatlisDual.equivLinearMap _ _ _ l (dualCoefficientTrace d f G a i x) :=
  MatlisDual.map_apply _ l x

/-- **Pullback is natural in the coefficient**: for `φ : G ⟶ G'` on `X`, pulling back along `f`
after `H_i(φ)` is `H_i(f^* φ)` after pulling back. -/
theorem pullback_comp_map {G G' : X.Modules} [G.IsFinitePresentation] [G'.IsFinitePresentation]
    (φ : G ⟶ G') (a : O) (i : ℕ) :
    pullback d K f G' a i ∘ₗ map K d φ a i =
      map K d ((Scheme.Modules.pullback f).map φ) a i ∘ₗ pullback d K f G a i := by
  ext l x
  simp only [LinearMap.comp_apply, pullback_apply, map_apply,
    dualCoefficientTrace_dualCoefficientMap]

/-- **Pushing forward a pulled-back class** evaluates against the trace of a pulled-back class:
`⟨f_* f^* λ, x⟩ = ⟨λ, Tr_f (f^* x)⟩`, so `f_* ∘ f^*` on coherent homology is the Matlis dual of
`Tr_f ∘ f^*` on the cohomology of the Serre-dual coefficient on `X`. -/
theorem pushforward_pullback_apply (G : X.Modules) [G.IsFinitePresentation] (a : O) (i : ℕ)
    (l : CoherentHomology O K d G a i) (x) :
    MatlisDual.equivLinearMap _ _ _ (pushforward d K f G a i (pullback d K f G a i l)) x =
      MatlisDual.equivLinearMap _ _ _ l (f.cohomologyTrace _ i (f.cohomologyPullback _ i x)) := by
  rw [pushforward_apply, pullback_apply, dualCoefficientTrace_dualCoefficientPullback]

end Pullback

section EquivDual

variable (K : Type v) [Field K] [Algebra O K] [IsFractionRing O K] (f : Y ⟶ X)
  [f.IsOver (Spec (.of O))] [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
  [IsIso (cotangentMap O f)]

/-- **The pullback on the `O/(a)`-linear dual is the dual of the trace**: for `a ≠ 0`, under the
identification `equivDual` of coherent homology with the `O/(a)`-linear dual of the cohomology of
the Serre-dual coefficient, the pullback along `f` is precomposition with `dualCoefficientTrace`. -/
theorem equivDual_pullback (G : X.Modules) [G.IsFinitePresentation] {a : O} (ha : a ≠ 0)
    (i : ℕ) (l : CoherentHomology O K d G a i) :
    equivDual K d ((Scheme.Modules.pullback f).obj G) ha i (pullback d K f G a i l) =
      equivDual K d G ha i l ∘ₗ
        (dualCoefficientTrace d f G a i).extendScalarsOfSurjective
          Ideal.Quotient.mk_surjective := by
  ext x
  apply divQuotient_injective (K := K) ha
  simp

end EquivDual

end AlgebraicGeometry.Scheme.Modules.CoherentHomology
