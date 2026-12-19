/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Grading
public import TauCeti.Geometry.ScatteringDiagram.KS.Map
public import TauCeti.Geometry.ScatteringDiagram.KS.Reconstruction.Equiv

/-!
# Naturality of KS reconstruction under coefficient maps

A degree-preserving graded Lie homomorphism `f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ`
commutes with finite sign factorization (`TauCeti.KSSpace.map_signFactor`), with finite
middle-factor reconstruction (`TauCeti.PositiveDegrees.map_reconstructFinite`), and with
completed reconstruction (`TauCeti.PositiveDegrees.mapDiagram_reconstruct`). Both reconstruction
identities hold as exact equalities of diagrams on the same bounded-degree hyperplane
arrangements, not merely up to equivalence.

On equivalence classes of consistent finite complexes and consistent completed diagrams, the
induced actions `TauCeti.KSComplex.mapClass` and `TauCeti.CompletedDiagram.mapClass` intertwine
the classification bijections `TauCeti.PositiveDegrees.finiteReconstructionEquiv` and
`TauCeti.PositiveDegrees.reconstructionEquiv` with the induced finite and completed BCH group
homomorphisms.

Finally, the three-dimensional Heisenberg Lie algebra graded with `X` and `Y` in degree one and
`Z` in degree two shows that `CompletedDiagram.mapDiagram` preserves equivalence without
reflecting it: over any nontrivial commutative rational algebra, the reconstructed diagrams of
`exp X * exp Y` and `exp Y * exp X` are inequivalent
(`TauCeti.not_equivalent_reconstruct_heisenberg`), whereas quotienting by the center (truncation
to order one) sends them to the same completed diagram
(`TauCeti.mapDiagram_truncation_reconstruct_heisenberg`).

## References

* T. Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*, §3.4,
  [arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4).
* Adapted from `Mei/Geometry/ScatteringDiagram/KS/Reconstruction/{Basic,Map,Heisenberg}.lean` and
  `Mei/Algebra/Lie/BCH/Sign/Map.lean` in
  [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
  `89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
  Original copyright (c) 2026 Mei contributors. Original authors: Claude, Codex.
-/

public section

noncomputable section

open TauCeti.CompletedGroup (projection)

namespace TauCeti

section Naturality

variable {N V R L L' L'' : Type*} [AddCommGroup N] [DecidableEq N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CommRing R] [SMul ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [LieRing L''] [LieAlgebra R L''] [LieAlgebra ℚ L''] [IsScalarTower ℚ R L'']
  {i : (N →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i}
  {s : KSSpace h} {d : PositiveDegrees N}
  {ℒ : N → Submodule R L} {ℳ : N → Submodule R L'} {ℋ : N → Submodule R L''}
  [GradedLieAlgebra ℒ] [GradedLieAlgebra ℳ] [GradedLieAlgebra ℋ]
  [IsPositiveGrading d ℒ] [IsPositiveGrading d ℳ] [IsPositiveGrading d ℋ]

namespace KSSpace

/-- Applying a degree-preserving graded Lie homomorphism commutes with extracting every finite
sign factor at a point. -/
@[simp]
theorem map_signFactor (s : KSSpace h) (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    {k : ℕ} (g : BCHGroup (d.truncatedLie ℒ k)) (x : V) (t : SignType) :
    BCHGroup.map ((f.truncatedMap k (PositiveDegreeMap.id_modulus k).le).restrictScalars ℚ)
        (s.signFactor d ℒ g x t) =
      s.signFactor d ℳ
        (BCHGroup.map
          ((f.truncatedMap k (PositiveDegreeMap.id_modulus k).le).restrictScalars ℚ) g)
        x t := by
  let F := BCHGroup.map ((f.truncatedMap k (PositiveDegreeMap.id_modulus k).le).restrictScalars ℚ)
  let a := (d.signFactorizationEquiv ℒ (s.evaluation x) k).symm g
  have hf (n) (y) (hy : y ∈ d.truncatedGrading ℒ k n) :
      f.truncatedMap k (PositiveDegreeMap.id_modulus k).le y ∈ d.truncatedGrading ℳ k n := by
    simpa only [PositiveDegreeMap.id_apply] using
      f.truncatedMap_mem k (PositiveDegreeMap.id_modulus k).le hy
  let b (u : SignType) : d.truncatedSignSubgroup ℳ (s.evaluation x) k u :=
    ⟨F (a u), (d.mem_truncatedSignSubgroup ℳ (s.evaluation x)).mpr <| by
      rw [BCHGroup.log_map, LieHom.restrictScalars_apply]
      exact map_mem_signSubalgebra (d.truncatedGrading ℒ k) (s.evaluation x)
        (d.truncatedGrading ℳ k)
        (f.truncatedMap k (PositiveDegreeMap.id_modulus k).le).toLinearMap.toAddMonoidHom hf
        ((d.mem_truncatedSignSubgroup ℒ (s.evaluation x)).mp (a u).property)⟩
  have hb : b = (d.signFactorizationEquiv ℳ (s.evaluation x) k).symm (F g) := by
    apply (d.signFactorizationEquiv ℳ (s.evaluation x) k).eq_symm_apply.mpr
    have ha := congrArg F ((d.signFactorizationEquiv ℒ (s.evaluation x) k).apply_symm_apply g)
    simpa only [PositiveDegrees.signFactorizationEquiv_apply, b, a, map_mul] using ha
  rw [signFactor_def, signFactor_def]
  exact congrArg (fun c => (c t : BCHGroup (d.truncatedLie ℳ k))) hb

end KSSpace

namespace KSComplex

/-- The action of a degree-preserving coefficient map on equivalence classes of consistent
order-`k` KS complexes. -/
def mapClass {k : ℕ} (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) :
    Quotient (consistentSetoid s d ℒ k) → Quotient (consistentSetoid s d ℳ k) :=
  Quotient.map (fun D => ⟨⟨D.val.fst, D.val.snd.map f⟩, D.property.map f⟩)
    fun _ _ he => consistentSetoid_apply.mpr ((consistentSetoid_apply.mp he).map f)

/-- On a represented class, `mapClass` maps the representative complex. -/
@[simp]
theorem mapClass_mk {k : ℕ} (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (D : {D : Σ C : FinitePolyhedralComplex h, KSComplex s d ℒ C k // D.snd.IsConsistent}) :
    mapClass f (Quotient.mk _ D) =
      Quotient.mk _ ⟨⟨D.val.fst, D.val.snd.map f⟩, D.property.map f⟩ := (rfl)

/-- The identity graded Lie homomorphism acts trivially on consistent order-`k` classes. -/
@[simp]
theorem mapClass_id {k : ℕ} (D : Quotient (consistentSetoid s d ℒ k)) :
    mapClass (GradedLieHom.id ℒ) D = D := by
  induction D using Quotient.inductionOn with
  | h D =>
    simp only [mapClass_mk, map_id]

/-- Successive coefficient changes on consistent order-`k` classes agree with any degree-preserving
graded Lie homomorphism acting as their composite. -/
theorem mapClass_mapClass {k : ℕ}
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (g : GradedLieHom (PositiveDegreeMap.id d) ℳ ℋ)
    (fg : GradedLieHom (PositiveDegreeMap.id d) ℒ ℋ) (hfg : ∀ x, fg x = g (f x))
    (D : Quotient (consistentSetoid s d ℒ k)) :
    mapClass g (mapClass f D) = mapClass fg D := by
  induction D using Quotient.inductionOn with
  | h D =>
    simp only [mapClass_mk, D.val.snd.map_map f g fg hfg]

end KSComplex

namespace CompletedDiagram

/-- The action of a degree-preserving coefficient map on equivalence classes of consistent
completed KS diagrams. -/
def mapClass (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) :
    Quotient (consistentSetoid s d ℒ) → Quotient (consistentSetoid s d ℳ) :=
  Quotient.map (fun D => ⟨D.val.mapDiagram f, D.property.mapDiagram f⟩)
    fun _ _ he => consistentSetoid_apply.mpr ((consistentSetoid_apply.mp he).mapDiagram f)

/-- On a represented class, `mapClass` maps the representative completed diagram. -/
@[simp]
theorem mapClass_mk (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (D : {D : CompletedDiagram s d ℒ // D.IsConsistent}) :
    mapClass f (Quotient.mk _ D) =
      Quotient.mk _ ⟨D.val.mapDiagram f, D.property.mapDiagram f⟩ := (rfl)

/-- The identity graded Lie homomorphism acts trivially on consistent completed classes. -/
@[simp]
theorem mapClass_id (D : Quotient (consistentSetoid s d ℒ)) :
    mapClass (GradedLieHom.id ℒ) D = D := by
  induction D using Quotient.inductionOn with
  | h D =>
    simp only [mapClass_mk, mapDiagram_id]

/-- Successive coefficient changes on consistent completed classes agree with any degree-preserving
graded Lie homomorphism acting as their composite. -/
theorem mapClass_mapClass
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (g : GradedLieHom (PositiveDegreeMap.id d) ℳ ℋ)
    (fg : GradedLieHom (PositiveDegreeMap.id d) ℒ ℋ) (hfg : ∀ x, fg x = g (f x))
    (D : Quotient (consistentSetoid s d ℒ)) :
    mapClass g (mapClass f D) = mapClass fg D := by
  induction D using Quotient.inductionOn with
  | h D =>
    simp only [mapClass_mk, D.val.mapDiagram_mapDiagram f g fg hfg]

/-- Passing to the order-`k` class commutes with changing coefficients. -/
@[simp]
theorem levelClass_mapClass (k : ℕ)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (D : Quotient (consistentSetoid s d ℒ)) :
    levelClass k (mapClass f D) = KSComplex.mapClass f (levelClass k D) := by
  induction D using Quotient.inductionOn with
  | h D =>
    rw [mapClass_mk, levelClass_mk, levelClass_mk, KSComplex.mapClass_mk]
    rfl

end CompletedDiagram

namespace PositiveDegrees

variable (s d)

/-- Finite middle-factor reconstruction commutes with degree-preserving coefficient changes as an
exact equality of KS complexes on the same bounded-degree arrangement. -/
@[simp]
theorem map_reconstructFinite
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) {k : ℕ}
    (g : BCHGroup (d.truncatedLie ℒ k)) :
    (d.reconstructFinite s ℒ g).map f =
      d.reconstructFinite s ℳ
        (BCHGroup.map
          ((f.truncatedMap k (PositiveDegreeMap.id_modulus k).le).restrictScalars ℚ) g) := by
  let := h.finiteDimensional
  ext P
  · rw [KSComplex.map_degree, d.reconstructFinite_degree_eq s ℒ ℳ g _]
  · have hP := (FinitePolyhedralComplex.mem_cellsOfCodimension.mp P.property).1
    obtain ⟨x, hx⟩ := (intrinsicInterior_nonempty
      ((d.arrangementComplex h k).isConvexPolyhedron hP).convex).mpr
        ((d.arrangementComplex h k).nonempty P hP)
    rw [KSComplex.map_label, d.reconstructFinite_label s ℒ g P hx,
      d.reconstructFinite_label s ℳ _ P hx, s.map_signFactor]

/-- Completed middle-factor reconstruction commutes with degree-preserving coefficient changes as
an exact equality of completed diagrams on the same arrangements. -/
@[simp]
theorem mapDiagram_reconstruct
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) (g : d.completedBCHGroup ℒ) :
    (d.reconstruct s ℒ g).mapDiagram f = d.reconstruct s ℳ (f.completedMap g) := by
  have hcomp : ((d.reconstruct s ℒ g).mapDiagram f).complex =
      (d.reconstruct s ℳ (f.completedMap g)).complex :=
    funext fun k => (d.reconstruct_complex s ℒ g k).trans
      (d.reconstruct_complex s ℳ (f.completedMap g) k).symm
  apply CompletedDiagram.ext hcomp
  refine Function.hfunext rfl fun k₁ k₂ hk => ?_
  subst hk
  have hL : HEq ((d.reconstruct s ℒ g).level k₁) (d.reconstructFinite s ℒ (projection k₁ g)) :=
    (cast_heq _ _).symm.trans (heq_of_eq (d.reconstruct_level s ℒ g k₁))
  have hR : HEq ((d.reconstruct s ℳ (f.completedMap g)).level k₁)
      (d.reconstructFinite s ℳ (projection k₁ (f.completedMap g))) :=
    (cast_heq _ _).symm.trans (heq_of_eq (d.reconstruct_level s ℳ (f.completedMap g) k₁))
  have hmap : ∀ {C₁ C₂ : FinitePolyhedralComplex h} {D₁ : KSComplex s d ℒ C₁ k₁}
      {D₂ : KSComplex s d ℒ C₂ k₁}, C₁ = C₂ → HEq D₁ D₂ → HEq (D₁.map f) (D₂.map f) := by
    rintro C _ D₁ D₂ rfl hD
    rw [eq_of_heq hD]
  refine (hmap (d.reconstruct_complex s ℒ g k₁) hL).trans ?_
  rw [d.map_reconstructFinite s f (projection k₁ g),
    ← f.projection_completedMap_of_le (PositiveDegreeMap.id_modulus k₁).le g]
  exact hR.symm

/-- The finite reconstruction equivalence is natural with respect to coefficient maps. -/
@[simp]
theorem finiteReconstructionEquiv_mapClass (k : ℕ)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (D : Quotient (KSComplex.consistentSetoid s d ℒ k)) :
    d.finiteReconstructionEquiv s ℳ k (KSComplex.mapClass f D) =
      BCHGroup.map ((f.truncatedMap k (PositiveDegreeMap.id_modulus k).le).restrictScalars ℚ)
        (d.finiteReconstructionEquiv s ℒ k D) := by
  induction D using Quotient.inductionOn with
  | h D =>
    simp only [KSComplex.mapClass_mk, finiteReconstructionEquiv_mk, KSComplex.map_degreePoint,
      KSComplex.map_negDegreePoint]
    exact D.property.transport_map f D.val.snd.degreePoint D.val.snd.negDegreePoint

/-- The inverse of the finite reconstruction equivalence is natural with respect to coefficient
maps. -/
theorem mapClass_finiteReconstructionEquiv_symm (k : ℕ)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) (g : BCHGroup (d.truncatedLie ℒ k)) :
    KSComplex.mapClass f ((d.finiteReconstructionEquiv s ℒ k).symm g) =
      (d.finiteReconstructionEquiv s ℳ k).symm
        (BCHGroup.map
          ((f.truncatedMap k (PositiveDegreeMap.id_modulus k).le).restrictScalars ℚ) g) := by
  simp only [finiteReconstructionEquiv_symm_apply, KSComplex.mapClass_mk,
    d.map_reconstructFinite s f g]

/-- The completed reconstruction equivalence is natural with respect to coefficient maps. -/
@[simp]
theorem reconstructionEquiv_mapClass
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (D : Quotient (CompletedDiagram.consistentSetoid s d ℒ)) :
    d.reconstructionEquiv s ℳ (CompletedDiagram.mapClass f D) =
      f.completedMap (d.reconstructionEquiv s ℒ D) := by
  induction D using Quotient.inductionOn with
  | h D =>
    simp only [CompletedDiagram.mapClass_mk, reconstructionEquiv_mk,
      CompletedDiagram.mapDiagram_degreePoint, CompletedDiagram.mapDiagram_negDegreePoint]
    exact D.property.transport_mapDiagram f D.val.degreePoint D.val.negDegreePoint

/-- The inverse of the completed reconstruction equivalence is natural with respect to coefficient
maps. -/
theorem mapClass_reconstructionEquiv_symm
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ) (g : d.completedBCHGroup ℒ) :
    CompletedDiagram.mapClass f ((d.reconstructionEquiv s ℒ).symm g) =
      (d.reconstructionEquiv s ℳ).symm (f.completedMap g) := by
  simp only [reconstructionEquiv_symm_apply, CompletedDiagram.mapClass_mk,
    d.mapDiagram_reconstruct s f g]

end PositiveDegrees

end Naturality

section Heisenberg

attribute [local instance 100] LieRing.ofAssociativeRing

open PositiveDegrees

variable (R : Type*) [CommRing R] [Algebra ℚ R]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : (ℤ →+ ℤ) →+ V} {h : Toric.IsIntegralLattice i} (s : KSSpace h)

/-- The reconstructed diagrams of `exp X * exp Y` and `exp Y * exp X` in the completed Heisenberg
BCH group are inequivalent over a nontrivial commutative rational algebra. -/
theorem not_equivalent_reconstruct_heisenberg [Nontrivial R] :
    ¬ (nonnegIntegers.reconstruct s (heisenbergGrading R)
        (nonnegIntegers.expToCompletion (heisenbergGrading R) (heisenbergX R) *
          nonnegIntegers.expToCompletion (heisenbergGrading R) (heisenbergY R))).Equivalent
      (nonnegIntegers.reconstruct s (heisenbergGrading R)
        (nonnegIntegers.expToCompletion (heisenbergGrading R) (heisenbergY R) *
          nonnegIntegers.expToCompletion (heisenbergGrading R) (heisenbergX R))) := by
  intro hE
  have heq :=
    ((nonnegIntegers.isConsistent_reconstruct s (heisenbergGrading R)
        _).equivalent_iff_transport_degreePoint_eq
      (nonnegIntegers.isConsistent_reconstruct s (heisenbergGrading R) _)).mp hE
  rw [nonnegIntegers.transport_reconstruct, nonnegIntegers.transport_reconstruct] at heq
  have h2 := congrArg (projection 2) heq
  rw [map_mul, map_mul, projection_expToCompletion, projection_expToCompletion] at h2
  have hlie : ⁅(nonnegIntegers.degreeIdeal (heisenbergGrading R) 2).mkQ (heisenbergX R),
      (nonnegIntegers.degreeIdeal (heisenbergGrading R) 2).mkQ (heisenbergY R)⁆ = 0 := by
    simpa only [BCHGroup.log_exp] using BCHGroup.commute_iff_lie_log_eq_zero.mp h2
  rw [← LieHom.map_lie, lie_heisenbergX_heisenbergY, LieIdeal.mkQ_eq_zero,
    degreeIdeal_heisenbergGrading_eq_bot R le_rfl, LieSubmodule.mem_bot] at hlie
  exact heisenbergZ_ne_zero hlie

/-- After quotienting the Heisenberg Lie algebra by its center (truncation to order one), the
reconstructed diagrams of `exp X * exp Y` and `exp Y * exp X` coincide. Together with
`not_equivalent_reconstruct_heisenberg`, this shows that `CompletedDiagram.mapDiagram` does not
reflect equivalence. -/
theorem mapDiagram_truncation_reconstruct_heisenberg :
    (nonnegIntegers.reconstruct s (heisenbergGrading R)
        (nonnegIntegers.expToCompletion (heisenbergGrading R) (heisenbergX R) *
          nonnegIntegers.expToCompletion (heisenbergGrading R) (heisenbergY R))).mapDiagram
        (GradedLieHom.truncation nonnegIntegers (heisenbergGrading R) 1) =
      (nonnegIntegers.reconstruct s (heisenbergGrading R)
        (nonnegIntegers.expToCompletion (heisenbergGrading R) (heisenbergY R) *
          nonnegIntegers.expToCompletion (heisenbergGrading R) (heisenbergX R))).mapDiagram
        (GradedLieHom.truncation nonnegIntegers (heisenbergGrading R) 1) := by
  rw [nonnegIntegers.mapDiagram_reconstruct, nonnegIntegers.mapDiagram_reconstruct,
    map_mul, map_mul, GradedLieHom.completedMap_expToCompletion,
    GradedLieHom.completedMap_expToCompletion]
  congr 1
  apply CompletedGroup.ext
  intro k
  rw [map_mul, map_mul, projection_expToCompletion, projection_expToCompletion]
  apply (BCHGroup.commute_exp_of_lie_eq_zero _).eq
  have hzero : (nonnegIntegers.degreeIdeal (heisenbergGrading R) 1).mkQ
      ⁅heisenbergX R, heisenbergY R⁆ = 0 := by
    rw [LieIdeal.mkQ_eq_zero, degreeIdeal_heisenbergGrading_one]
    exact lie_mem_center_heisenberg (heisenbergX R) (heisenbergY R)
  rw [← LieHom.map_lie, GradedLieHom.truncation_apply, GradedLieHom.truncation_apply,
    ← LieHom.map_lie, hzero, map_zero]

end Heisenberg

end TauCeti
