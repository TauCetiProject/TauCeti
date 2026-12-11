/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.BaseChange
public import TauCeti.Algebra.TemperleyLieb.Category.Dagger
public import TauCeti.Algebra.TemperleyLieb.Category.MarkovTrace
public import TauCeti.Algebra.TemperleyLieb.Conj

/-!
# The analytic adjoint on Temperley–Lieb diagrams

At a self-adjoint loop parameter, applying the scalar involution to the coefficients and
reflecting the diagrams vertically gives a conjugate-linear adjoint on every morphism space.
On endomorphisms it agrees with the generator-fixing adjoint of the presented algebra through
`TemperleyLieb.presentedTLEquiv`. The reflection alone is the linear diagram dagger.

The two operations act separately on the closure trace: coefficient conjugation conjugates its
value and vertical reflection preserves it. This identifies the Hermitian Markov form with
the diagram closure pairing in which the coefficients of the first argument are conjugated.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, Definition 2.1.5, for reflection.
* D. Penneys, *Unitary Quantum Symmetries Lite*, Chapter 4, Facts 4.4.14, for the adjoint and
  Hermitian Markov pairing.
-/

public section

open CategoryTheory

namespace TauCeti

namespace TLCat

variable {R S : Type*} [CommRing R] [CommRing S] {δ : R} {δ' : S}

/-- Changing coefficients commutes with vertical reflection of diagrams. -/
@[simp]
theorem mapRingHom_map_verticalReflectHom (φ : R →+* S) (hδ : φ δ = δ') {n m : ℕ}
    (f : (of n : TLCat R δ) ⟶ of m) :
    (mapRingHom φ hδ).map (verticalReflectHom n m f) =
      verticalReflectHom n m ((mapRingHom φ hδ).map f) := by
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg => simp only [map_add, Functor.map_add, hf, hg]
  | smul r f hf => simp only [map_smul, mapRingHom_map_smul, hf]
  | basis x =>
    rw [verticalReflectHom_diagBasis, mapRingHom_map_diagBasis, mapRingHom_map_diagBasis]
    exact (verticalReflectHom_diagBasis n m x).symm

end TLCat

namespace TLAlg

variable {R : Type*} [CommRing R] {δ : R} {n : ℕ}

/-- The diagram generator is invariant under vertical reflection. -/
@[simp]
theorem star_e (i : Fin (n - 1)) : star (e R δ i) = e R δ i := by
  apply End.ext
  simp only [End.star_asHom, asHom_e, TLCat.dagger_eq_verticalReflectHom,
    TLCat.verticalReflectHom_linearize_map]
  congr 1
  apply TLDiagCat.hom_ext
  simp only [TLDiagCat.diagram_e, TLDiagram.verticalReflect_cast, TLDiagram.verticalReflect_tensor,
    TLDiagram.verticalReflect_comp, TLDiagram.verticalReflect_cup, TLDiagram.verticalReflect_cap,
    TLDiagram.verticalReflect_id]

end TLAlg

namespace TemperleyLieb

variable {R S : Type*} [CommRing R] [CommRing S] {δ : R} {δ' : S} {n : ℕ}

/-- The presentation comparison identifies coefficient change with applying the ring map to
each diagram coefficient. -/
@[simp]
theorem toTLAlg_mapRingHom (φ : R →+* S) (hδ : φ δ = δ') (x : TemperleyLieb R δ n) :
    toTLAlg S δ' n (mapRingHom n φ hδ x) =
      End.of ((TLCat.mapRingHom φ hδ).map (toTLAlg R δ n x).asHom) := by
  apply End.ext
  induction x using TemperleyLieb.induction with
  | e i => simp
  | algebraMap r =>
    simp only [mapRingHom_algebraMap, AlgHom.commutes, End.algebraMap_asHom,
      TLCat.mapRingHom_map_smul, CategoryTheory.Functor.map_id]
    rfl
  | add x y hx hy => simp only [map_add, End.add_asHom, Functor.map_add, hx, hy]
  | mul x y hx hy => simp only [map_mul, End.mul_asHom, Functor.map_comp, hx, hy]

end TemperleyLieb

namespace TLCat

variable {R : Type*} [CommRing R] [StarRing R] {δ : R} {n m k : ℕ}

/-- The analytic adjoint of a linear Temperley–Lieb morphism reflects each diagram vertically
and applies the scalar involution to its coefficient. Self-adjointness of the loop parameter
ensures that the adjoint is a morphism in the same category. -/
noncomputable def adjoint (hδ : IsSelfAdjoint δ) (f : (of n : TLCat R δ) ⟶ of m) :
    (of m : TLCat R δ) ⟶ of n :=
  dagger ((mapRingHom (starRingEnd R) hδ.star_eq).map f)

/-- The diagram adjoint applies the coefficient involution before reflecting. -/
theorem adjoint_apply (hδ : IsSelfAdjoint δ) (f : (of n : TLCat R δ) ⟶ of m) :
    adjoint hδ f = dagger ((mapRingHom (starRingEnd R) hδ.star_eq).map f) := (rfl)

/-- The analytic adjoint fixes identities. -/
@[simp]
theorem adjoint_id (hδ : IsSelfAdjoint δ) :
    adjoint hδ (𝟙 (of n : TLCat R δ)) = 𝟙 (of n : TLCat R δ) := by
  simp only [adjoint_apply, CategoryTheory.Functor.map_id, dagger_id]
  rfl

/-- The analytic adjoint reverses composition. -/
@[simp]
theorem adjoint_comp (hδ : IsSelfAdjoint δ)
    (f : (of n : TLCat R δ) ⟶ of m) (g : (of m : TLCat R δ) ⟶ of k) :
    adjoint hδ (f ≫ g) = adjoint hδ g ≫ adjoint hδ f := by
  simp [adjoint_apply, dagger_comp]

/-- The analytic adjoint sends the zero morphism to zero. -/
@[simp]
theorem adjoint_zero (hδ : IsSelfAdjoint δ) :
    adjoint hδ (0 : (of n : TLCat R δ) ⟶ of m) = 0 := by
  simp [adjoint_apply]

/-- The analytic adjoint is additive. -/
@[simp]
theorem adjoint_add (hδ : IsSelfAdjoint δ) (f g : (of n : TLCat R δ) ⟶ of m) :
    adjoint hδ (f + g) = adjoint hδ f + adjoint hδ g := by
  simp [adjoint_apply]

/-- The analytic adjoint conjugates scalars. -/
@[simp]
theorem adjoint_smul (hδ : IsSelfAdjoint δ) (r : R) (f : (of n : TLCat R δ) ⟶ of m) :
    adjoint hδ (r • f) = star r • adjoint hδ f := by
  simp only [adjoint_apply, mapRingHom_map_smul, starRingEnd_apply, dagger_smul_eq_smul_dagger]

/-- The adjoint sends a cup to a cap. -/
@[simp]
theorem adjoint_cup (hδ : IsSelfAdjoint δ) :
    adjoint hδ (cup : (of 0 : TLCat R δ) ⟶ of 2) = cap := by
  simp [adjoint_apply]

/-- The adjoint sends a cap to a cup. -/
@[simp]
theorem adjoint_cap (hδ : IsSelfAdjoint δ) :
    adjoint hδ (cap : (of 2 : TLCat R δ) ⟶ of 0) = cup := by
  simp [adjoint_apply]

/-- The analytic adjoint fixes the diagram generators. -/
@[simp]
theorem adjoint_linearize_map_e (hδ : IsSelfAdjoint δ) (i : Fin (n - 1)) :
    adjoint hδ ((linearize R δ).map (TLDiagCat.e n i)) =
      (linearize R δ).map (TLDiagCat.e n i) := by
  rw [adjoint_apply, mapRingHom_map_linearize_map, ← TLAlg.asHom_e, ← End.star_asHom,
    TLAlg.star_e]

/-- On a planar-matching basis vector, the analytic adjoint is vertical reflection. -/
@[simp]
theorem adjoint_diagBasis (hδ : IsSelfAdjoint δ) (p : PlanarMatching (n + m)) :
    adjoint hδ (diagBasis (of n : TLCat R δ) (of m) p) =
      verticalReflectHom n m (diagBasis (of n : TLCat R δ) (of m) p) := by
  rw [adjoint_apply, mapRingHom_map_diagBasis]
  rfl

/-- Reflecting twice and conjugating twice recovers the original morphism. -/
@[simp]
theorem adjoint_adjoint (hδ : IsSelfAdjoint δ) (f : (of n : TLCat R δ) ⟶ of m) :
    adjoint hδ (adjoint hδ f) = f := by
  simp only [adjoint_apply, dagger_eq_verticalReflectHom, ← mapRingHom_map_verticalReflectHom,
    verticalReflectHom_verticalReflectHom]
  exact hom_ext (Finsupp.ext fun p => by
    simp only [coeff_mapRingHom_map, Finsupp.mapRange_apply, starRingEnd_apply, star_star])

end TLCat

namespace TemperleyLieb

variable {R : Type*} [CommRing R] [StarRing R] {δ : R} {n : ℕ}
  [hδ : Fact (IsSelfAdjoint δ)]

/-- The presentation isomorphism sends the native adjoint to the analytic adjoint of diagrams. -/
@[simp]
theorem asHom_toTLAlg_star (x : TemperleyLieb R δ n) :
    (toTLAlg R δ n (star x)).asHom = TLCat.adjoint hδ.out (toTLAlg R δ n x).asHom := by
  let E := presentedTLEquiv R δ n
  let f (a : TemperleyLieb R δ n) := E.symm (End.of (TLCat.adjoint hδ.out (E a).asHom))
  have hf : f = star := by
    apply star_unique
    · intro a b
      apply E.injective
      simp [f, End.add_asHom]
    · intro a b
      apply E.injective
      apply End.ext
      simp [f, End.mul_asHom]
    · intro r a
      apply E.injective
      simp [f]
    · apply E.injective
      simp [f]
    · intro i
      apply E.injective
      apply End.ext
      simp [f, E]
  simpa only [f, E, AlgEquiv.apply_symm_apply, presentedTLEquiv_apply] using
    congrArg (fun a => (E a).asHom) (congrFun hf x).symm

end TemperleyLieb

namespace TLAlg

open TemperleyLieb (presentedTLEquiv isMarkovTrace_trace_comp_toTLAlg)

variable {R : Type*} [CommRing R] {δ : R} {n : ℕ}

/-- The closure trace is invariant under the coefficient-preserving diagram reflection. -/
@[simp]
theorem trace_star (x : TLAlg R δ n) : trace R δ n (star x) = trace R δ n x := by
  -- With the trivial involution on coefficients the analytic adjoint is vertical reflection.
  let : StarRing R := starRingOfComm
  have hstar (r : R) : star r = r := rfl
  let : Fact (IsSelfAdjoint δ) := ⟨rfl⟩
  obtain ⟨x, rfl⟩ := (presentedTLEquiv R δ n).surjective x
  have hadj : presentedTLEquiv R δ n (star x) = star (presentedTLEquiv R δ n x) := by
    apply End.ext
    simp only [TemperleyLieb.presentedTLEquiv_apply, TemperleyLieb.asHom_toTLAlg_star,
      TLCat.adjoint_apply, End.star_asHom]
    congr 1
    exact TLCat.hom_ext (Finsupp.ext fun p => by
      rw [TLCat.coeff_mapRingHom_map, Finsupp.mapRange_apply]
      rfl)
  rw [← hadj]
  simpa only [TemperleyLieb.presentedTLEquiv_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, hstar] using isMarkovTrace_trace_comp_toTLAlg.map_star n x

variable [StarRing R] {δ' : R}

/-- Conjugating the loop parameter and all diagram coefficients conjugates the closure trace. -/
@[simp]
theorem trace_mapRingHom_star (hδ : star δ = δ') (x : TLAlg R δ n) :
    trace R δ' n (End.of ((TLCat.mapRingHom (starRingEnd R) hδ).map x.asHom)) =
      star (trace R δ n x) := by
  obtain ⟨x, rfl⟩ := (presentedTLEquiv R δ n).surjective x
  rw [TemperleyLieb.presentedTLEquiv_apply, ← TemperleyLieb.toTLAlg_mapRingHom,
    ← TemperleyLieb.conjEquivOfStarEq_apply]
  exact isMarkovTrace_trace_comp_toTLAlg.map_conjEquivOfStarEq
    isMarkovTrace_trace_comp_toTLAlg hδ x

/-- Closing the analytic adjoint of a diagram conjugates its closure trace. -/
@[simp]
theorem trace_adjoint (hδ : IsSelfAdjoint δ) (x : TLAlg R δ n) :
    trace R δ n (End.of (TLCat.adjoint hδ x.asHom)) = star (trace R δ n x) := by
  rw [TLCat.adjoint_apply]
  -- The outer dagger is the diagram algebra star viewed on the underlying morphism.
  let y : TLAlg R δ n := End.of ((TLCat.mapRingHom (starRingEnd R) hδ.star_eq).map x.asHom)
  calc
    _ = trace R δ n (star y) := (rfl)
    _ = star (trace R δ n x) := (trace_star y).trans (trace_mapRingHom_star hδ.star_eq x)

/-- The Hermitian closure pairing is conjugate-linear in the first diagram. Its value on
`x, y` is the closure of the product of the analytic adjoint of `x` with `y`. -/
noncomputable def traceAdjointForm (hδ : IsSelfAdjoint δ) :
    TLAlg R δ n →ₗ⋆[R] TLAlg R δ n →ₗ[R] R :=
  let adj : TLAlg R δ n →ₗ⋆[R] TLAlg R δ n :=
    { toFun := fun x => End.of (TLCat.adjoint hδ x.asHom)
      map_add' := by
        intro x y
        simp
      map_smul' := by
        intro r x
        simp [starRingEnd_apply] }
  ((LinearMap.mul R _).compr₂ (trace R δ n)).comp adj

/-- Evaluation of the Hermitian closure pairing. -/
@[simp]
theorem traceAdjointForm_apply (hδ : IsSelfAdjoint δ) (x y : TLAlg R δ n) :
    traceAdjointForm hδ x y = trace R δ n (End.of (TLCat.adjoint hδ x.asHom) * y) := (rfl)

/-- The diagram pairing is the Hermitian Markov pairing under the presentation isomorphism. -/
theorem traceAdjointForm_presentedTLEquiv [hδ : Fact (IsSelfAdjoint δ)]
    (x y : TemperleyLieb R δ n) :
    traceAdjointForm hδ.out (presentedTLEquiv R δ n x) (presentedTLEquiv R δ n y) =
      (trace R δ n ∘ₗ (TemperleyLieb.toTLAlg R δ n).toLinearMap).traceSesqForm x y := by
  simp only [traceAdjointForm_apply, TemperleyLieb.presentedTLEquiv_apply,
    ← TemperleyLieb.asHom_toTLAlg_star, LinearMap.traceSesqForm_apply,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]

/-- The closure pairing is Hermitian without a positivity assumption on the loop parameter. -/
theorem traceAdjointForm_isSymm (hδ : IsSelfAdjoint δ) :
    (traceAdjointForm (n := n) hδ).IsSymm := by
  let : Fact (IsSelfAdjoint δ) := ⟨hδ⟩
  constructor
  intro x y
  obtain ⟨x, rfl⟩ := (presentedTLEquiv R δ n).surjective x
  obtain ⟨y, rfl⟩ := (presentedTLEquiv R δ n).surjective y
  rw [traceAdjointForm_presentedTLEquiv, traceAdjointForm_presentedTLEquiv]
  exact (isMarkovTrace_trace_comp_toTLAlg.traceSesqForm_isSymm n).eq x y

/-- Adding a straight strand scales the Hermitian closure pairing by the loop parameter. -/
theorem traceAdjointForm_incl (hδ : IsSelfAdjoint δ) (x y : TLAlg R δ n) :
    traceAdjointForm hδ (incl R δ n x) (incl R δ n y) = δ * traceAdjointForm hδ x y := by
  cases n with
  | zero =>
    obtain ⟨r, rfl⟩ := TLCat.endZeroAlgEquiv.symm.surjective x
    obtain ⟨s, rfl⟩ := TLCat.endZeroAlgEquiv.symm.surjective y
    simp [TLCat.endZeroAlgEquiv_symm_apply, Algebra.algebraMap_eq_smul_one]
    ac_rfl
  | succ n =>
    let : Fact (IsSelfAdjoint δ) := ⟨hδ⟩
    obtain ⟨x, rfl⟩ := (presentedTLEquiv R δ (n + 1)).surjective x
    obtain ⟨y, rfl⟩ := (presentedTLEquiv R δ (n + 1)).surjective y
    have hincl (a : TemperleyLieb R δ (n + 1)) :
        incl R δ (n + 1) (presentedTLEquiv R δ (n + 1) a) =
          presentedTLEquiv R δ (n + 2) (TemperleyLieb.strandIncl a) := by
      simp only [TemperleyLieb.presentedTLEquiv_apply, TemperleyLieb.toTLAlg_strandIncl]
    simp only [hincl, traceAdjointForm_presentedTLEquiv]
    exact isMarkovTrace_trace_comp_toTLAlg.traceSesqForm_strandIncl x y

end TLAlg

end TauCeti
