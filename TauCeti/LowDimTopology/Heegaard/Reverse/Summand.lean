/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Reverse.Alpha
public import TauCeti.LowDimTopology.Heegaard.Summand

/-!
# Reversing curve orientations and the classes `ε(x, y)`

The orientations of the attaching curves recorded by `TauCeti.HeegaardRegionSystem` are auxiliary
choices. Reversing those of some `α`-curves (`TauCeti.HeegaardRegionSystem.reverseAlpha`) or of all
the `β`-curves (`TauCeti.HeegaardRegionSystem.reverseBeta`) keeps the generators, and this file
shows that it keeps the classes `ε(x, y)` (`TauCeti.HeegaardRegionSystem.epsilon`) of
Ozsváth–Szabó as well, which read the spin^c structures of the generators on the incidence data.

**Chains.** A `1`-chain on `α ∪ β` records a coefficient on the arc starting at each point. On a
reversed curve the arc starting at `p` is the original arc ending at `p`, the one starting at
`alphaNext⁻¹ p` (or `betaNext⁻¹ p`), traversed backwards. So a chain of the original diagram is read
in the reversed one by moving each coefficient on a reversed curve to the reversed arc and changing
its sign (`TauCeti.HeegaardRegionSystem.reverseAlphaChain`,
`TauCeti.HeegaardRegionSystem.reverseBetaChain`). This identification of chains keeps boundaries,
so it carries cycles to cycles and combinations of whole curves to combinations of whole curves,
and it carries the boundary of each domain to the boundary of the same domain in the reversed
diagram (`TauCeti.HeegaardRegionSystem.domainBoundary_reverseAlpha`,
`TauCeti.HeegaardRegionSystem.domainBoundary_reverseBeta`). Hence it identifies the groups in which
the classes `ε` live (`TauCeti.HeegaardRegionSystem.reverseAlphaCurveHomologyEquiv`,
`TauCeti.HeegaardRegionSystem.reverseBetaCurveHomologyEquiv`).

**`ε`-classes.** A chain connecting two generators is read as a chain connecting them in the
reversed diagram, so the identification carries `ε(x, y)` to `ε(x, y)`
(`TauCeti.HeegaardRegionSystem.epsilon_reverseAlphaGeneratorEquiv`,
`TauCeti.HeegaardRegionSystem.epsilon_reverseBetaGeneratorEquiv`). The generators of the two
diagrams are the same, so reversal identifies their `ε`-classes
(`TauCeti.HeegaardRegionSystem.reverseAlphaEpsilonClassEquiv`,
`TauCeti.HeegaardRegionSystem.reverseBetaEpsilonClassEquiv`), compatibly with the differences
`ε(c, d)` of classes.

The moves defined through a reversal, the handle slide over a curve oriented oppositely along the
region of the slide (`TauCeti.HeegaardRegionSystem.oppositeHandleSlide`) and the finger move across
a `β`-arc having the finger on its left (`TauCeti.HeegaardRegionSystem.leftFingerMove`), transport
the classes `ε` by composing these identifications with the transport along the move of the
reversed diagram.

## Main definitions

* `TauCeti.HeegaardRegionSystem.reverseAlphaChain`, `TauCeti.HeegaardRegionSystem.reverseBetaChain`:
  the identifications of `1`-chains on `α ∪ β`.
* `TauCeti.HeegaardRegionSystem.reverseAlphaCurveHomologyEquiv`,
  `TauCeti.HeegaardRegionSystem.reverseBetaCurveHomologyEquiv`: the induced identifications of
  curve homology groups.
* `TauCeti.HeegaardRegionSystem.reverseAlphaEpsilonClassEquiv`,
  `TauCeti.HeegaardRegionSystem.reverseBetaEpsilonClassEquiv`: the identifications of
  `ε`-classes.

## Main results

* `TauCeti.HeegaardRegionSystem.epsilon_reverseAlphaGeneratorEquiv`,
  `TauCeti.HeegaardRegionSystem.epsilon_reverseBetaGeneratorEquiv`: reversal carries `ε(x, y)` to
  `ε(x, y)`.
* `TauCeti.HeegaardRegionSystem.epsilonClass_reverseAlphaGeneratorEquiv_eq_iff`,
  `TauCeti.HeegaardRegionSystem.epsilonClass_reverseBetaGeneratorEquiv_eq_iff`: reversal preserves
  and reflects lying in the same `ε`-class.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (the classes `ε(x, y)`).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

/-! ### Reversing some `α`-curves -/

section Alpha

variable (s : Finset (Fin n))

/-- **The `1`-chains on `α ∪ β` after reversing the `α`-curves of `s`.** On a reversed curve the
arc starting at `p` is the original arc starting at `H.alphaNext.symm p`, traversed backwards, so it
carries minus the coefficient of that arc. The other coefficients are unchanged. -/
def reverseAlphaChain : (Point → ℤ) × (Point → ℤ) ≃+ (Point → ℤ) × (Point → ℤ) where
  toFun e := (fun p => if H.alpha p ∈ s then -e.1 (H.alphaNext.symm p) else e.1 p, e.2)
  invFun e := (fun p => if H.alpha p ∈ s then -e.1 (H.alphaNext p) else e.1 p, e.2)
  left_inv e := Prod.ext (funext fun p => by by_cases hp : H.alpha p ∈ s <;> simp [hp]) rfl
  right_inv e := Prod.ext (funext fun p => by by_cases hp : H.alpha p ∈ s <;> simp [hp]) rfl
  map_add' e f := Prod.ext (funext fun p => by by_cases hp : H.alpha p ∈ s <;> simp [hp, add_comm])
    rfl

variable {H s} {p : Point}

/-- On a reversed `α`-curve, the coefficient on the reversed arc starting at `p` is minus the
coefficient on the original arc ending at `p`. -/
@[simp]
theorem reverseAlphaChain_fst_of_mem (e : (Point → ℤ) × (Point → ℤ)) (hp : H.alpha p ∈ s) :
    (H.reverseAlphaChain s e).1 p = -e.1 (H.alphaNext.symm p) :=
  ite_eq_left hp

@[simp]
theorem reverseAlphaChain_fst_of_notMem (e : (Point → ℤ) × (Point → ℤ)) (hp : H.alpha p ∉ s) :
    (H.reverseAlphaChain s e).1 p = e.1 p :=
  ite_eq_right hp

/-- The coefficients on the `β`-arcs are unchanged. -/
@[simp]
theorem reverseAlphaChain_snd (e : (Point → ℤ) × (Point → ℤ)) :
    (H.reverseAlphaChain s e).2 = e.2 :=
  (rfl)

/-- Read back in the original diagram, the coefficient on the original arc starting at `p` of a
reversed `α`-curve is minus the coefficient on the reversed arc starting at `H.alphaNext p`. -/
@[simp]
theorem reverseAlphaChain_symm_fst_of_mem (e : (Point → ℤ) × (Point → ℤ)) (hp : H.alpha p ∈ s) :
    ((H.reverseAlphaChain s).symm e).1 p = -e.1 (H.alphaNext p) :=
  ite_eq_left hp

@[simp]
theorem reverseAlphaChain_symm_fst_of_notMem (e : (Point → ℤ) × (Point → ℤ))
    (hp : H.alpha p ∉ s) : ((H.reverseAlphaChain s).symm e).1 p = e.1 p :=
  ite_eq_right hp

/-- Read back in the original diagram, the coefficients on the `β`-arcs are unchanged. -/
@[simp]
theorem reverseAlphaChain_symm_snd (e : (Point → ℤ) × (Point → ℤ)) :
    ((H.reverseAlphaChain s).symm e).2 = e.2 :=
  (rfl)

variable (H s)

/-- The boundary of the `α`-part of a chain is the same in the two diagrams. -/
@[simp]
theorem alphaArcBoundary_reverseAlpha_reverseAlphaChain_fst (e : (Point → ℤ) × (Point → ℤ)) :
    (H.reverseAlpha s).alphaArcBoundary (H.reverseAlphaChain s e).1 = H.alphaArcBoundary e.1 := by
  funext q
  by_cases hq : H.alpha q ∈ s
  · have hq' : H.alpha (H.alphaNext q) ∈ s := by rwa [alpha_alphaNext]
    rw [alphaArcBoundary_reverseAlpha_apply_of_mem _ hq, reverseAlphaChain_fst_of_mem _ hq',
      reverseAlphaChain_fst_of_mem _ hq, Equiv.symm_apply_apply, alphaArcBoundary_apply]
    abel
  · have hq' : H.alpha (H.alphaNext.symm q) ∉ s := by rwa [alpha_alphaNext_symm]
    rw [alphaArcBoundary_reverseAlpha_apply_of_notMem _ hq, alphaArcBoundary_apply,
      alphaArcBoundary_apply, reverseAlphaChain_fst_of_notMem _ hq',
      reverseAlphaChain_fst_of_notMem _ hq]

/-- **The identification of chains keeps boundaries.** -/
theorem arcBoundary_reverseAlpha_reverseAlphaChain (e : (Point → ℤ) × (Point → ℤ)) :
    (H.reverseAlpha s).arcBoundary (H.reverseAlphaChain s e) = H.arcBoundary e := by
  simp

/-- The boundary of a domain in the reversed diagram is the reading of its boundary in the original
diagram. -/
theorem domainBoundary_reverseAlpha (D : Region → ℤ) :
    (H.reverseAlpha s).domainBoundary D = H.reverseAlphaChain s (H.domainBoundary D) := by
  refine Prod.ext (funext fun p => ?_) (by simp)
  by_cases hp : H.alpha p ∈ s
  · simpa [reverseAlphaChain_fst_of_mem _ hp] using alphaBoundary_reverseAlpha_apply_of_mem D hp
  · simpa [reverseAlphaChain_fst_of_notMem _ hp] using
      alphaBoundary_reverseAlpha_apply_of_notMem D hp

variable {H s}

/-- A chain is a cycle of the reversed diagram exactly when it is the reading of a cycle. -/
theorem reverseAlphaChain_mem_arcCycles_reverseAlpha_iff {e : (Point → ℤ) × (Point → ℤ)} :
    H.reverseAlphaChain s e ∈ (H.reverseAlpha s).arcCycles ↔ e ∈ H.arcCycles := by
  simp only [mem_arcCycles_iff, alphaArcBoundary_reverseAlpha_reverseAlphaChain_fst,
    reverseAlphaChain_snd, betaArcBoundary_reverseAlpha]

/-- A chain is a combination of whole curves of the reversed diagram exactly when it is the reading
of a combination of whole curves. -/
theorem reverseAlphaChain_mem_curveCycles_reverseAlpha_iff {e : (Point → ℤ) × (Point → ℤ)} :
    H.reverseAlphaChain s e ∈ (H.reverseAlpha s).curveCycles ↔ e ∈ H.curveCycles := by
  simp only [mem_curveCycles_iff, alphaArcBoundary_reverseAlpha_reverseAlphaChain_fst,
    reverseAlphaChain_snd, betaArcBoundary_reverseAlpha]

/-- A chain is a relation of the reversed diagram exactly when it is the reading of a relation:
the two diagrams have the same domains, and their boundaries correspond. -/
@[simp]
theorem reverseAlphaChain_mem_arcRelations_reverseAlpha_iff {e : (Point → ℤ) × (Point → ℤ)} :
    H.reverseAlphaChain s e ∈ (H.reverseAlpha s).arcRelations ↔ e ∈ H.arcRelations := by
  simp only [mem_arcRelations_iff, domainBoundary_reverseAlpha, ← map_sub,
    reverseAlphaChain_mem_curveCycles_reverseAlpha_iff]

variable (H s)

/-- **Curve homology after reversing some `α`-curves.** The identification of chains
`TauCeti.HeegaardRegionSystem.reverseAlphaChain` identifies the groups in which the classes `ε`
live. -/
def reverseAlphaCurveHomologyEquiv : H.CurveHomology ≃+ (H.reverseAlpha s).CurveHomology :=
  CurveHomology.mapEquiv H (H.reverseAlpha s) (H.reverseAlphaChain s)
    (fun _ => reverseAlphaChain_mem_arcCycles_reverseAlpha_iff)
    fun _ => reverseAlphaChain_mem_arcRelations_reverseAlpha_iff

/-- The identification sends the class of a cycle to the class of its reading. -/
@[simp]
theorem reverseAlphaCurveHomologyEquiv_mk (e : H.arcCycles) :
    H.reverseAlphaCurveHomologyEquiv s (CurveHomology.mk H e) =
      CurveHomology.mk (H.reverseAlpha s)
        ⟨H.reverseAlphaChain s e,
          reverseAlphaChain_mem_arcCycles_reverseAlpha_iff.mpr e.property⟩ :=
  CurveHomology.mapEquiv_mk _ _ _ _ _ e

/-- The inverse identification sends the class of a cycle of the reversed diagram to the class of
the chain it reads. -/
@[simp]
theorem reverseAlphaCurveHomologyEquiv_symm_mk (e : (H.reverseAlpha s).arcCycles) :
    (H.reverseAlphaCurveHomologyEquiv s).symm (CurveHomology.mk (H.reverseAlpha s) e) =
      CurveHomology.mk H
        ⟨(H.reverseAlphaChain s).symm e,
          (reverseAlphaChain_mem_arcCycles_reverseAlpha_iff (s := s)).mp (by simp)⟩ :=
  CurveHomology.mapEquiv_symm_mk _ _ _ _ _ e

variable {H s} in
/-- A chain connecting two generators is read as a chain connecting them in the reversed
diagram. -/
theorem isConnectingChain_reverseAlpha_reverseAlphaChain_iff {x y : H.Generator}
    {e : (Point → ℤ) × (Point → ℤ)} :
    (H.reverseAlpha s).IsConnectingChain (H.reverseAlphaGeneratorEquiv s x)
        (H.reverseAlphaGeneratorEquiv s y) (H.reverseAlphaChain s e) ↔
      H.IsConnectingChain x y e := by
  simp only [isConnectingChain_iff, alphaArcBoundary_reverseAlpha_reverseAlphaChain_fst,
    reverseAlphaChain_snd, betaArcBoundary_reverseAlpha, generatorChain_reverseAlphaGeneratorEquiv]

/-- **Reversing some `α`-curves transports the classes `ε`**: the class `ε(x, y)` in the reversed
diagram is the image of the class `ε(x, y)` in the original one. -/
@[simp]
theorem epsilon_reverseAlphaGeneratorEquiv (x y : H.Generator) :
    (H.reverseAlpha s).epsilon (H.reverseAlphaGeneratorEquiv s x)
        (H.reverseAlphaGeneratorEquiv s y) =
      H.reverseAlphaCurveHomologyEquiv s (H.epsilon x y) := by
  obtain ⟨e, he⟩ := H.exists_isConnectingChain x y
  rw [he.epsilon_eq, (isConnectingChain_reverseAlpha_reverseAlphaChain_iff.mpr he).epsilon_eq,
    reverseAlphaCurveHomologyEquiv_mk]

variable {H s} in
/-- Reversing some `α`-curves does not change the `ε`-classes: two generators lie in the same class
of the reversed diagram exactly when they lie in the same class of the original one. -/
@[simp]
theorem epsilonClass_reverseAlphaGeneratorEquiv_eq_iff {x y : H.Generator} :
    (H.reverseAlpha s).epsilonClass (H.reverseAlphaGeneratorEquiv s x) =
        (H.reverseAlpha s).epsilonClass (H.reverseAlphaGeneratorEquiv s y) ↔
      H.epsilonClass x = H.epsilonClass y :=
  epsilonClass_eq_epsilonClass_iff_of_epsilon_eq (H.reverseAlphaCurveHomologyEquiv s).injective
    (H.epsilon_reverseAlphaGeneratorEquiv s)

/-- The identification of the `ε`-classes of a diagram with those of the diagram with some
`α`-curves reversed, sending the class of `x` to the class of `x`. -/
noncomputable def reverseAlphaEpsilonClassEquiv :
    H.EpsilonClass ≃ (H.reverseAlpha s).EpsilonClass :=
  EpsilonClass.equivOfSurjective (H.reverseAlphaGeneratorEquiv s)
    (fun _ _ => epsilonClass_reverseAlphaGeneratorEquiv_eq_iff)
    ((epsilonClass_surjective _).comp (H.reverseAlphaGeneratorEquiv s).surjective)

/-- The identification sends the class of `x` to the class of `x` in the reversed diagram. -/
@[simp]
theorem reverseAlphaEpsilonClassEquiv_epsilonClass (x : H.Generator) :
    H.reverseAlphaEpsilonClassEquiv s (H.epsilonClass x) =
      (H.reverseAlpha s).epsilonClass (H.reverseAlphaGeneratorEquiv s x) :=
  EpsilonClass.equivOfSurjective_epsilonClass _ _ _ x

/-- **Reversing some `α`-curves transports the differences of `ε`-classes.** -/
@[simp]
theorem EpsilonClass.epsilon_reverseAlphaEpsilonClassEquiv (c d : H.EpsilonClass) :
    EpsilonClass.epsilon (H.reverseAlpha s) (H.reverseAlphaEpsilonClassEquiv s c)
        (H.reverseAlphaEpsilonClassEquiv s d) =
      H.reverseAlphaCurveHomologyEquiv s (EpsilonClass.epsilon H c d) :=
  EpsilonClass.epsilon_equivOfSurjective _ _ (H.epsilon_reverseAlphaGeneratorEquiv s) c d

end Alpha

/-! ### Reversing the `β`-curves -/

section Beta

/-- **The `1`-chains on `α ∪ β` after reversing the `β`-curves.** The arc starting at `p` of the
reversed diagram is the original arc starting at `H.betaNext.symm p`, traversed backwards, so it
carries minus the coefficient of that arc. The coefficients on the `α`-arcs are unchanged. -/
def reverseBetaChain : (Point → ℤ) × (Point → ℤ) ≃+ (Point → ℤ) × (Point → ℤ) where
  toFun e := (e.1, fun p => -e.2 (H.betaNext.symm p))
  invFun e := (e.1, fun p => -e.2 (H.betaNext p))
  left_inv e := Prod.ext rfl (funext fun p => by simp)
  right_inv e := Prod.ext rfl (funext fun p => by simp)
  map_add' e f := Prod.ext rfl (funext fun p => by simp [add_comm])

variable {H}

/-- The coefficients on the `α`-arcs are unchanged. -/
@[simp]
theorem reverseBetaChain_fst (e : (Point → ℤ) × (Point → ℤ)) : (H.reverseBetaChain e).1 = e.1 :=
  (rfl)

/-- The coefficient on the reversed `β`-arc starting at `p` is minus the coefficient on the
original arc ending at `p`. -/
@[simp]
theorem reverseBetaChain_snd_apply (e : (Point → ℤ) × (Point → ℤ)) (p : Point) :
    (H.reverseBetaChain e).2 p = -e.2 (H.betaNext.symm p) :=
  (rfl)

/-- Read back in the original diagram, the coefficients on the `α`-arcs are unchanged. -/
@[simp]
theorem reverseBetaChain_symm_fst (e : (Point → ℤ) × (Point → ℤ)) :
    (H.reverseBetaChain.symm e).1 = e.1 :=
  (rfl)

/-- Read back in the original diagram, the coefficient on the original `β`-arc starting at `p` is
minus the coefficient on the reversed arc starting at `H.betaNext p`. -/
@[simp]
theorem reverseBetaChain_symm_snd_apply (e : (Point → ℤ) × (Point → ℤ)) (p : Point) :
    (H.reverseBetaChain.symm e).2 p = -e.2 (H.betaNext p) :=
  (rfl)

variable (H)

/-- The boundary of the `β`-part of a chain is the same in the two diagrams. -/
@[simp]
theorem betaArcBoundary_reverseBeta_reverseBetaChain_snd (e : (Point → ℤ) × (Point → ℤ)) :
    H.reverseBeta.betaArcBoundary (H.reverseBetaChain e).2 = H.betaArcBoundary e.2 := by
  funext q
  rw [betaArcBoundary_reverseBeta_apply, reverseBetaChain_snd_apply, reverseBetaChain_snd_apply,
    Equiv.symm_apply_apply, betaArcBoundary_apply]
  abel

/-- **The identification of chains keeps boundaries.** -/
theorem arcBoundary_reverseBeta_reverseBetaChain (e : (Point → ℤ) × (Point → ℤ)) :
    H.reverseBeta.arcBoundary (H.reverseBetaChain e) = H.arcBoundary e := by
  simp

/-- The boundary of a domain in the reversed diagram is the reading of its boundary in the original
diagram. -/
theorem domainBoundary_reverseBeta (D : Region → ℤ) :
    H.reverseBeta.domainBoundary D = H.reverseBetaChain (H.domainBoundary D) :=
  Prod.ext (by simp) (funext fun p => by simp)

variable {H}

/-- A chain is a cycle of the reversed diagram exactly when it is the reading of a cycle. -/
theorem reverseBetaChain_mem_arcCycles_reverseBeta_iff {e : (Point → ℤ) × (Point → ℤ)} :
    H.reverseBetaChain e ∈ H.reverseBeta.arcCycles ↔ e ∈ H.arcCycles := by
  simp only [mem_arcCycles_iff, betaArcBoundary_reverseBeta_reverseBetaChain_snd,
    reverseBetaChain_fst, alphaArcBoundary_reverseBeta]

/-- A chain is a combination of whole curves of the reversed diagram exactly when it is the reading
of a combination of whole curves. -/
theorem reverseBetaChain_mem_curveCycles_reverseBeta_iff {e : (Point → ℤ) × (Point → ℤ)} :
    H.reverseBetaChain e ∈ H.reverseBeta.curveCycles ↔ e ∈ H.curveCycles := by
  simp only [mem_curveCycles_iff, betaArcBoundary_reverseBeta_reverseBetaChain_snd,
    reverseBetaChain_fst, alphaArcBoundary_reverseBeta]

/-- A chain is a relation of the reversed diagram exactly when it is the reading of a relation. -/
@[simp]
theorem reverseBetaChain_mem_arcRelations_reverseBeta_iff {e : (Point → ℤ) × (Point → ℤ)} :
    H.reverseBetaChain e ∈ H.reverseBeta.arcRelations ↔ e ∈ H.arcRelations := by
  simp only [mem_arcRelations_iff, domainBoundary_reverseBeta, ← map_sub,
    reverseBetaChain_mem_curveCycles_reverseBeta_iff]

variable (H)

/-- **Curve homology after reversing the `β`-curves.** The identification of chains
`TauCeti.HeegaardRegionSystem.reverseBetaChain` identifies the groups in which the classes `ε`
live. -/
def reverseBetaCurveHomologyEquiv : H.CurveHomology ≃+ H.reverseBeta.CurveHomology :=
  CurveHomology.mapEquiv H H.reverseBeta H.reverseBetaChain
    (fun _ => reverseBetaChain_mem_arcCycles_reverseBeta_iff)
    fun _ => reverseBetaChain_mem_arcRelations_reverseBeta_iff

/-- The identification sends the class of a cycle to the class of its reading. -/
@[simp]
theorem reverseBetaCurveHomologyEquiv_mk (e : H.arcCycles) :
    H.reverseBetaCurveHomologyEquiv (CurveHomology.mk H e) =
      CurveHomology.mk H.reverseBeta
        ⟨H.reverseBetaChain e, reverseBetaChain_mem_arcCycles_reverseBeta_iff.mpr e.property⟩ :=
  CurveHomology.mapEquiv_mk _ _ _ _ _ e

/-- The inverse identification sends the class of a cycle of the reversed diagram to the class of
the chain it reads. -/
@[simp]
theorem reverseBetaCurveHomologyEquiv_symm_mk (e : H.reverseBeta.arcCycles) :
    H.reverseBetaCurveHomologyEquiv.symm (CurveHomology.mk H.reverseBeta e) =
      CurveHomology.mk H
        ⟨H.reverseBetaChain.symm e, reverseBetaChain_mem_arcCycles_reverseBeta_iff.mp (by simp)⟩ :=
  CurveHomology.mapEquiv_symm_mk _ _ _ _ _ e

variable {H} in
/-- A chain connecting two generators is read as a chain connecting them in the reversed
diagram. -/
theorem isConnectingChain_reverseBeta_reverseBetaChain_iff {x y : H.Generator}
    {e : (Point → ℤ) × (Point → ℤ)} :
    H.reverseBeta.IsConnectingChain (H.reverseBetaGeneratorEquiv x) (H.reverseBetaGeneratorEquiv y)
        (H.reverseBetaChain e) ↔
      H.IsConnectingChain x y e := by
  simp only [isConnectingChain_iff, betaArcBoundary_reverseBeta_reverseBetaChain_snd,
    reverseBetaChain_fst, alphaArcBoundary_reverseBeta, generatorChain_reverseBetaGeneratorEquiv]

/-- **Reversing the `β`-curves transports the classes `ε`**: the class `ε(x, y)` in the reversed
diagram is the image of the class `ε(x, y)` in the original one. -/
@[simp]
theorem epsilon_reverseBetaGeneratorEquiv (x y : H.Generator) :
    H.reverseBeta.epsilon (H.reverseBetaGeneratorEquiv x) (H.reverseBetaGeneratorEquiv y) =
      H.reverseBetaCurveHomologyEquiv (H.epsilon x y) := by
  obtain ⟨e, he⟩ := H.exists_isConnectingChain x y
  rw [he.epsilon_eq, (isConnectingChain_reverseBeta_reverseBetaChain_iff.mpr he).epsilon_eq,
    reverseBetaCurveHomologyEquiv_mk]

variable {H} in
/-- Reversing the `β`-curves does not change the `ε`-classes: two generators lie in the same class
of the reversed diagram exactly when they lie in the same class of the original one. -/
@[simp]
theorem epsilonClass_reverseBetaGeneratorEquiv_eq_iff {x y : H.Generator} :
    H.reverseBeta.epsilonClass (H.reverseBetaGeneratorEquiv x) =
        H.reverseBeta.epsilonClass (H.reverseBetaGeneratorEquiv y) ↔
      H.epsilonClass x = H.epsilonClass y :=
  epsilonClass_eq_epsilonClass_iff_of_epsilon_eq H.reverseBetaCurveHomologyEquiv.injective
    H.epsilon_reverseBetaGeneratorEquiv

/-- The identification of the `ε`-classes of a diagram with those of the diagram with its
`β`-curves reversed, sending the class of `x` to the class of `x`. -/
noncomputable def reverseBetaEpsilonClassEquiv : H.EpsilonClass ≃ H.reverseBeta.EpsilonClass :=
  EpsilonClass.equivOfSurjective H.reverseBetaGeneratorEquiv
    (fun _ _ => epsilonClass_reverseBetaGeneratorEquiv_eq_iff)
    ((epsilonClass_surjective _).comp H.reverseBetaGeneratorEquiv.surjective)

/-- The identification sends the class of `x` to the class of `x` in the reversed diagram. -/
@[simp]
theorem reverseBetaEpsilonClassEquiv_epsilonClass (x : H.Generator) :
    H.reverseBetaEpsilonClassEquiv (H.epsilonClass x) =
      H.reverseBeta.epsilonClass (H.reverseBetaGeneratorEquiv x) :=
  EpsilonClass.equivOfSurjective_epsilonClass _ _ _ x

/-- **Reversing the `β`-curves transports the differences of `ε`-classes.** -/
@[simp]
theorem EpsilonClass.epsilon_reverseBetaEpsilonClassEquiv (c d : H.EpsilonClass) :
    EpsilonClass.epsilon H.reverseBeta (H.reverseBetaEpsilonClassEquiv c)
        (H.reverseBetaEpsilonClassEquiv d) =
      H.reverseBetaCurveHomologyEquiv (EpsilonClass.epsilon H c d) :=
  EpsilonClass.epsilon_equivOfSurjective _ _ H.epsilon_reverseBetaGeneratorEquiv c d

end Beta

end HeegaardRegionSystem

end TauCeti
