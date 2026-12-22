/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.BaseChange
public import TauCeti.Algebra.TemperleyLieb.Category.Dagger
public import TauCeti.Algebra.TemperleyLieb.Category.MarkovTrace
public import TauCeti.Algebra.TemperleyLieb.Category.Presentation
public import TauCeti.Algebra.TemperleyLieb.Conj
public import TauCeti.CategoryTheory.Preadditive.Endomorphism
import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# The analytic adjoint on the Temperley–Lieb diagram algebras

The diagram algebra `TauCeti.TLAlg R δ n` carries the vertical reflection `star`, which turns
diagrams upside down and fixes the coefficients (`TauCeti.TLCat.instDaggerCategory`). It is
`R`-linear, so for a complex loop value it is not the analytic adjoint `†` of the presented
algebra (`TauCeti.TemperleyLieb.instStarRing`), which is conjugate-linear. This file supplies the
missing coefficient conjugation on the diagram side and identifies the composite with `†`.

For a ring homomorphism `φ : R →+* S` with `φ δ = δ'`, the base-change functor
`TauCeti.TLCat.mapRingHom` induces the coefficient change `TauCeti.TLAlg.mapRingHom` of diagram
algebras, applying `φ` to every coefficient in the diagram basis. It fixes the generators,
commutes with vertical reflection and with the tower inclusion, and it corresponds to the
coefficient change `TauCeti.TemperleyLieb.mapRingHom` of the presented algebras under the
comparison map `TauCeti.TemperleyLieb.toTLAlg` (`TauCeti.TemperleyLieb.toTLAlg_mapRingHom`), and
it carries the diagrammatic trace at `δ` to its image under `φ` (`TauCeti.TLAlg.trace_mapRingHom`).
Along `starRingEnd R` it gives **coefficient conjugation** `κ`,
`TauCeti.TLAlg.conjEquivOfStarEq : TLAlg R δ n ≃+* TLAlg R δ' n` for `star δ = δ'`, which
conjugates the diagrammatic trace (`TauCeti.TLAlg.trace_conjEquivOfStarEq`).

The diagrammatic trace is invariant under vertical reflection (`TauCeti.TLAlg.trace_star`): the
reflected trace is again tracial, multiplied by `δ` under the tower inclusion and Markov, since
the generators are reflection invariant (`TauCeti.TLAlg.star_e`) and reflection commutes with
the tower inclusion (`TauCeti.TLAlg.incl_star`), so `TauCeti.TLAlg.eq_trace` applies.

For a self-adjoint loop value the **diagram adjoint** `TauCeti.TLAlg.adjoint` is
`x ↦ star (κ x)`, a conjugate-linear, product-reversing involution fixing every generator. By
the uniqueness of the analytic adjoint (`TauCeti.TemperleyLieb.star_unique`), `toTLAlg` carries
`†` to it (`TauCeti.TemperleyLieb.toTLAlg_star`), so the diagram adjoint is
`presentedTLEquiv ∘ † ∘ presentedTLEquiv⁻¹` (`TauCeti.TLAlg.adjoint_eq`). The two halves combine
to `trace (adjoint x) = star (trace x)` (`TauCeti.TLAlg.trace_adjoint`), and the Hermitian form
`(x, y) ↦ T_n(x† y)` of any Markov trace is the diagrammatic pairing with the first argument
reflected and conjugated
(`TauCeti.TemperleyLieb.IsMarkovTrace.traceSesqForm_eq_trace_adjoint_mul`).

## Main definitions

* `TauCeti.TLAlg.mapRingHom`: coefficient change of diagram algebras along `φ : R →+* S`.
* `TauCeti.TLAlg.conjEquivOfStarEq`: coefficient conjugation `TLAlg R δ n ≃+* TLAlg R δ' n`.
* `TauCeti.TLAlg.adjoint`: the diagram adjoint, vertical reflection composed with coefficient
  conjugation.

## Main results

* `TauCeti.TemperleyLieb.toTLAlg_mapRingHom`, `TauCeti.TemperleyLieb.toTLAlg_conjEquivOfStarEq`:
  the comparison map intertwines the coefficient changes on the two sides.
* `TauCeti.TLAlg.trace_star`: the diagrammatic trace is invariant under vertical reflection.
* `TauCeti.TLAlg.trace_mapRingHom`, `TauCeti.TLAlg.trace_conjEquivOfStarEq`: coefficient change
  applies `φ` to the trace, so coefficient conjugation conjugates it.
* `TauCeti.TemperleyLieb.toTLAlg_star`, `TauCeti.TLAlg.adjoint_eq`: the analytic adjoint of the
  presented algebra is the diagram adjoint.
* `TauCeti.TLAlg.trace_adjoint`: the trace of the adjoint is the conjugate of the trace.
* `TauCeti.TemperleyLieb.IsMarkovTrace.traceSesqForm_eq_trace_adjoint_mul`: the Hermitian trace
  form is the diagrammatic pairing `tr̂ (star (κ x) * y)`.

## References

* D. Penneys, *Unitary Quantum Symmetries Lite*, Chapter 4, for the adjoint and the Hermitian
  form of the Temperley–Lieb algebras.
* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, Definition 2.1.5
  for the vertical reflection of diagrams.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v

namespace TLAlg

/-! ### Coefficient change -/

section MapRingHom

variable {R : Type u} [CommRing R] {δ : R} {S : Type v} [CommRing S] {δ' : S}

/-- **Coefficient change** of diagram algebras along a ring homomorphism `φ : R →+* S` with
`φ δ = δ'`: the ring homomorphism `TLAlg R δ n →+* TLAlg S δ' n` applying `φ` to every coefficient
in the diagram basis, induced by the base-change functor `TauCeti.TLCat.mapRingHom`. -/
noncomputable def mapRingHom (φ : R →+* S) (hδ : φ δ = δ') (n : ℕ) :
    TLAlg R δ n →+* TLAlg S δ' n :=
  (TLCat.mapRingHom φ hδ).mapEndRingHom (TLCat.of n)

@[simp]
theorem asHom_mapRingHom (φ : R →+* S) (hδ : φ δ = δ') {n : ℕ} (x : TLAlg R δ n) :
    (mapRingHom φ hδ n x).asHom = (TLCat.mapRingHom φ hδ).map x.asHom :=
  Functor.mapEndRingHom_apply_asHom _ _ x

/-- Coefficient change sends each basis diagram to the same basis diagram. -/
@[simp]
theorem mapRingHom_of_diagBasis (φ : R →+* S) (hδ : φ δ = δ') {n : ℕ}
    (x : PlanarMatching (n + n)) :
    mapRingHom φ hδ n (End.of (TLCat.diagBasis (TLCat.of n) (TLCat.of n) x)) =
      End.of (TLCat.diagBasis (TLCat.of n) (TLCat.of n) x) :=
  End.ext <| (asHom_mapRingHom φ hδ _).trans
    (TLCat.mapRingHom_map_diagBasis φ hδ (X := TLCat.of n) (Y := TLCat.of n) x)

/-- Coefficient change is `φ`-semilinear. -/
@[simp]
theorem mapRingHom_smul (φ : R →+* S) (hδ : φ δ = δ') {n : ℕ} (r : R) (x : TLAlg R δ n) :
    mapRingHom φ hδ n (r • x) = φ r • mapRingHom φ hδ n x :=
  End.ext <| by
    rw [asHom_mapRingHom, End.smul_asHom, End.smul_asHom, asHom_mapRingHom,
      TLCat.mapRingHom_map_smul]

/-- Coefficient change fixes every generator. -/
@[simp]
theorem mapRingHom_e (φ : R →+* S) (hδ : φ δ = δ') {n : ℕ} (i : Fin (n - 1)) :
    mapRingHom φ hδ n (e R δ i) = e S δ' i :=
  End.ext <| by rw [asHom_mapRingHom, asHom_e, asHom_e, TLCat.mapRingHom_map_linearize_map]

/-- Coefficient change commutes with vertical reflection. -/
@[simp]
theorem mapRingHom_star (φ : R →+* S) (hδ : φ δ = δ') {n : ℕ} (x : TLAlg R δ n) :
    mapRingHom φ hδ n (star x) = star (mapRingHom φ hδ n x) := by
  obtain ⟨f⟩ := x
  refine End.ext ?_
  simp only [asHom_mapRingHom, End.star_asHom, TLCat.dagger_eq_verticalReflectHom]
  induction f using TLCat.hom_induction with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | smul r f hf => simp [hf]
  | basis x =>
    rw [TLCat.verticalReflectHom_diagBasis, TLCat.mapRingHom_map_diagBasis (X := TLCat.of n),
      TLCat.mapRingHom_map_diagBasis (X := TLCat.of n)]
    exact (TLCat.verticalReflectHom_diagBasis n n x).symm

/-- Coefficient change commutes with the tower inclusion. -/
@[simp]
theorem mapRingHom_incl (φ : R →+* S) (hδ : φ δ = δ') {n : ℕ} (x : TLAlg R δ n) :
    mapRingHom φ hδ (n + 1) (incl R δ n x) = incl S δ' n (mapRingHom φ hδ n x) := by
  obtain ⟨f⟩ := x
  induction f using TLCat.hom_induction with
  | zero => simp [End.of_zero]
  | add f g hf hg => simp only [End.of_add, map_add, hf, hg]
  | smul r f hf => simp only [End.of_smul, map_smul, mapRingHom_smul, hf]
  | basis x =>
    rw [incl_diagBasis, mapRingHom_of_diagBasis, mapRingHom_of_diagBasis, incl_diagBasis]

end MapRingHom

/-! ### Vertical reflection and the diagrammatic trace -/

section Reflection

variable {R : Type u} [CommRing R] {δ : R}

/-- Every diagram generator is invariant under vertical reflection. -/
@[simp]
theorem star_e {n : ℕ} (i : Fin (n - 1)) : star (e R δ i) = e R δ i := by
  refine End.ext ?_
  rw [End.star_asHom, TLCat.dagger_eq_verticalReflectHom, asHom_e,
    TLCat.verticalReflectHom_linearize_map]
  congr 1
  refine TLDiagCat.hom_ext ?_
  simp [TLDiagCat.diagram_e]

/-- The tower inclusion commutes with vertical reflection. -/
@[simp]
theorem incl_star {n : ℕ} (x : TLAlg R δ n) : incl R δ n (star x) = star (incl R δ n x) := by
  obtain ⟨a, rfl⟩ := TemperleyLieb.toTLAlg_surjective R δ n x
  induction a using TemperleyLieb.induction with
  | e i => simp
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one, TLCat.star_smul_end]
  | add x y hx hy => simp only [map_add, star_add, hx, hy]
  | mul x y hx hy => simp only [map_mul, star_mul, hx, hy]

/-- **The diagrammatic trace is invariant under vertical reflection**: turning a diagram upside
down does not change the number of circles of its closure. -/
@[simp]
theorem trace_star {n : ℕ} (x : TLAlg R δ n) : trace R δ n (star x) = trace R δ n x := by
  -- Vertical reflection is `R`-linear, and the reflected trace satisfies the axioms
  -- characterizing the diagrammatic trace.
  let starₗ (n : ℕ) : TLAlg R δ n →ₗ[R] TLAlg R δ n :=
    { toFun := star
      map_add' := star_add
      map_smul' := TLCat.star_smul_end _ }
  have h : (fun n ↦ trace R δ n ∘ₗ starₗ n) = trace R δ := by
    refine eq_trace ?_ (fun n x y ↦ ?_) (fun n x ↦ ?_) (fun n x ↦ ?_)
    · simp [starₗ]
    · simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, starₗ, star_mul]
      exact trace_mul_comm _ _
    · simp [starₗ, ← incl_star]
    · simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, starₗ, star_mul,
        star_e, ← incl_star]
      rw [trace_mul_comm, trace_incl_mul_e_last]
  exact LinearMap.congr_fun (congrFun h n) x

end Reflection

end TLAlg

namespace TemperleyLieb

variable {R : Type u} [CommRing R] {δ : R} {S : Type v} [CommRing S] {δ' : S}

/-- The comparison map intertwines the coefficient changes of the presented and of the diagram
algebras. -/
@[simp]
theorem toTLAlg_mapRingHom (φ : R →+* S) (hδ : φ δ = δ') {n : ℕ} (x : TemperleyLieb R δ n) :
    toTLAlg S δ' n (mapRingHom n φ hδ x) = TLAlg.mapRingHom φ hδ n (toTLAlg R δ n x) := by
  have h : (toTLAlg S δ' n : TemperleyLieb S δ' n →+* TLAlg S δ' n).comp (mapRingHom n φ hδ) =
      (TLAlg.mapRingHom φ hδ n).comp (toTLAlg R δ n : TemperleyLieb R δ n →+* TLAlg R δ n) :=
    ringHom_ext (fun r ↦ by simp [Algebra.algebraMap_eq_smul_one]) fun i ↦ by simp
  exact RingHom.congr_fun h x

end TemperleyLieb

namespace TLAlg

variable {R : Type u} [CommRing R] {δ : R} {S : Type v} [CommRing S] {δ' : S} in
/-- **Coefficient change maps the diagrammatic trace to its image under `φ`**: a diagram whose
closure has `c` circles has trace `δ ^ c`, and `φ (δ ^ c) = δ' ^ c`. -/
@[simp]
theorem trace_mapRingHom (φ : R →+* S) (hδ : φ δ = δ') :
    ∀ {n : ℕ} (x : TLAlg R δ n), trace S δ' n (mapRingHom φ hδ n x) = φ (trace R δ n x)
  | 0, x | 1, x => by
    -- On at most one strand every element is a scalar.
    obtain ⟨a, rfl⟩ := TemperleyLieb.toTLAlg_surjective R δ _ x
    rw [TemperleyLieb.eq_algebraMap_aug_of_le_one (by decide) a, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, mapRingHom_smul, map_one]
    simp [hδ]
  | n + 2, x => by
    -- By the tower normal form, it suffices to treat included elements and products around the
    -- last generator, which reduce to `n + 1` strands.
    obtain ⟨a, rfl⟩ := TemperleyLieb.toTLAlg_surjective R δ (n + 2) x
    have ha := (TemperleyLieb.span_strandIncl_union_strandIncl_mul_e_last_mul_eq_top
      (R := R) (δ := δ) n).ge (Submodule.mem_top (x := a))
    induction ha using Submodule.span_induction with
    | mem a ha =>
      rcases ha with ⟨b, rfl⟩ | ⟨⟨b, c⟩, rfl⟩
      · simp [trace_mapRingHom φ hδ, hδ]
      · simp only [map_mul, TemperleyLieb.toTLAlg_strandIncl, TemperleyLieb.toTLAlg_e,
          mapRingHom_incl, mapRingHom_e]
        rw [← trace_condExp (x := incl S δ' _ _ * _ * _), condExp_incl_mul_e_last_mul_incl,
          ← trace_condExp (x := incl R δ _ _ * _ * _), condExp_incl_mul_e_last_mul_incl,
          ← map_mul, trace_mapRingHom φ hδ]
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, ha, hb]
    | smul r a _ ha => simp only [map_smul, mapRingHom_smul, smul_eq_mul, map_mul, ha]

/-! ### Coefficient conjugation -/

section Conj

variable {R : Type u} [CommRing R] [StarRing R] {δ δ' : R}

/-- **Coefficient conjugation** of diagram algebras: when `star δ = δ'`, the ring isomorphism
`TLAlg R δ n ≃+* TLAlg R δ' n` conjugating every coefficient in the diagram basis. It is the
coefficient change `TauCeti.TLAlg.mapRingHom` along `starRingEnd R`, with inverse the coefficient
change in the other direction, and it corresponds to `TauCeti.TemperleyLieb.conjEquivOfStarEq`
under the comparison maps (`TauCeti.TemperleyLieb.toTLAlg_conjEquivOfStarEq`). -/
noncomputable def conjEquivOfStarEq (h : star δ = δ') (n : ℕ) : TLAlg R δ n ≃+* TLAlg R δ' n :=
  have h' : star δ' = δ := star_eq_iff_star_eq.mp h
  RingEquiv.ofRingHom (mapRingHom (starRingEnd R) h n) (mapRingHom (starRingEnd R) h' n)
    (RingHom.ext fun x ↦ by
      obtain ⟨a, rfl⟩ := TemperleyLieb.toTLAlg_surjective R δ' n x
      simp [← TemperleyLieb.toTLAlg_mapRingHom, ← TemperleyLieb.conjEquivOfStarEq_apply])
    (RingHom.ext fun x ↦ by
      obtain ⟨a, rfl⟩ := TemperleyLieb.toTLAlg_surjective R δ n x
      simp [← TemperleyLieb.toTLAlg_mapRingHom, ← TemperleyLieb.conjEquivOfStarEq_apply])

/-- Coefficient conjugation is the coefficient change along `starRingEnd R`. -/
theorem conjEquivOfStarEq_apply (h : star δ = δ') {n : ℕ} (x : TLAlg R δ n) :
    conjEquivOfStarEq h n x = mapRingHom (starRingEnd R) h n x :=
  (rfl)

/-- The inverse of coefficient conjugation is coefficient conjugation in the other direction. -/
@[simp]
theorem conjEquivOfStarEq_symm (h : star δ = δ') (n : ℕ) :
    (conjEquivOfStarEq h n).symm = conjEquivOfStarEq (star_eq_iff_star_eq.mp h) n :=
  (rfl)

/-- Coefficient conjugation is involutive. -/
@[simp]
theorem conjEquivOfStarEq_apply_self (h : star δ = δ') (h' : star δ' = δ) {n : ℕ}
    (x : TLAlg R δ n) : conjEquivOfStarEq h' n (conjEquivOfStarEq h n x) = x :=
  (conjEquivOfStarEq h n).symm_apply_apply x

/-- Coefficient conjugation fixes every generator. -/
@[simp]
theorem conjEquivOfStarEq_e (h : star δ = δ') {n : ℕ} (i : Fin (n - 1)) :
    conjEquivOfStarEq h n (e R δ i) = e R δ' i :=
  mapRingHom_e _ h i

/-- Coefficient conjugation is conjugate-linear. -/
@[simp]
theorem conjEquivOfStarEq_smul (h : star δ = δ') {n : ℕ} (r : R) (x : TLAlg R δ n) :
    conjEquivOfStarEq h n (r • x) = star r • conjEquivOfStarEq h n x :=
  mapRingHom_smul _ h r x

/-- Coefficient conjugation commutes with vertical reflection. -/
@[simp]
theorem conjEquivOfStarEq_star (h : star δ = δ') {n : ℕ} (x : TLAlg R δ n) :
    conjEquivOfStarEq h n (star x) = star (conjEquivOfStarEq h n x) :=
  mapRingHom_star _ h x

/-- Coefficient conjugation commutes with the tower inclusion. -/
@[simp]
theorem conjEquivOfStarEq_incl (h : star δ = δ') {n : ℕ} (x : TLAlg R δ n) :
    conjEquivOfStarEq h (n + 1) (incl R δ n x) = incl R δ' n (conjEquivOfStarEq h n x) :=
  mapRingHom_incl _ h x

/-- **Coefficient conjugation conjugates the diagrammatic trace.** -/
@[simp]
theorem trace_conjEquivOfStarEq (h : star δ = δ') {n : ℕ} (x : TLAlg R δ n) :
    trace R δ' n (conjEquivOfStarEq h n x) = star (trace R δ n x) :=
  (trace_mapRingHom _ h x).trans (starRingEnd_apply _)

end Conj

end TLAlg

namespace TemperleyLieb

variable {R : Type u} [CommRing R] [StarRing R] {δ δ' : R}

/-- The comparison map intertwines coefficient conjugation of the presented and of the diagram
algebras. -/
@[simp]
theorem toTLAlg_conjEquivOfStarEq (h : star δ = δ') {n : ℕ} (x : TemperleyLieb R δ n) :
    toTLAlg R δ' n (conjEquivOfStarEq h n x) = TLAlg.conjEquivOfStarEq h n (toTLAlg R δ n x) := by
  rw [conjEquivOfStarEq_apply, TLAlg.conjEquivOfStarEq_apply, toTLAlg_mapRingHom]

end TemperleyLieb

namespace TLAlg

/-! ### The diagram adjoint -/

section Adjoint

variable {R : Type u} [CommRing R] [StarRing R] {δ : R} [hδ : Fact (IsSelfAdjoint δ)] {n : ℕ}

/-- The **diagram adjoint** on the diagram algebra at a self-adjoint loop value: vertical
reflection composed with coefficient conjugation, `x ↦ star (κ x)`. It is the conjugate-linear,
product-reversing involution fixing every generator, and it corresponds to the analytic adjoint
of the presented algebra (`TauCeti.TemperleyLieb.toTLAlg_star`). Vertical reflection `star` alone
is `R`-linear and differs from it whenever the coefficients are not self-adjoint. -/
noncomputable def adjoint (x : TLAlg R δ n) : TLAlg R δ n :=
  star (conjEquivOfStarEq hδ.out.star_eq n x)

/-- The diagram adjoint is vertical reflection after coefficient conjugation. -/
theorem adjoint_eq_star_conjEquivOfStarEq (x : TLAlg R δ n) :
    adjoint x = star (conjEquivOfStarEq hδ.out.star_eq n x) :=
  (rfl)

/-- The diagram adjoint is coefficient conjugation after vertical reflection. -/
theorem adjoint_eq_conjEquivOfStarEq_star (x : TLAlg R δ n) :
    adjoint x = conjEquivOfStarEq hδ.out.star_eq n (star x) :=
  (conjEquivOfStarEq_star _ x).symm

@[simp]
theorem adjoint_zero : adjoint (0 : TLAlg R δ n) = 0 := by
  simp [adjoint]

@[simp]
theorem adjoint_add (x y : TLAlg R δ n) : adjoint (x + y) = adjoint x + adjoint y := by
  simp [adjoint]

@[simp]
theorem adjoint_one : adjoint (1 : TLAlg R δ n) = 1 := by
  simp [adjoint]

/-- The diagram adjoint reverses products. -/
@[simp]
theorem adjoint_mul (x y : TLAlg R δ n) : adjoint (x * y) = adjoint y * adjoint x := by
  simp [adjoint]

/-- The diagram adjoint is conjugate-linear. -/
@[simp]
theorem adjoint_smul (r : R) (x : TLAlg R δ n) : adjoint (r • x) = star r • adjoint x := by
  simp [adjoint, TLCat.star_smul_end]

/-- The diagram adjoint is involutive. -/
@[simp]
theorem adjoint_adjoint (x : TLAlg R δ n) : adjoint (adjoint x) = x := by
  rw [adjoint_eq_conjEquivOfStarEq_star, adjoint, star_star]
  exact (conjEquivOfStarEq hδ.out.star_eq n).symm_apply_apply x

/-- The diagram adjoint fixes every generator. -/
@[simp]
theorem adjoint_e (i : Fin (n - 1)) : adjoint (e R δ i) = e R δ i := by
  simp [adjoint]

/-- The diagram adjoint commutes with the tower inclusion. -/
@[simp]
theorem adjoint_incl (x : TLAlg R δ n) : adjoint (incl R δ n x) = incl R δ n (adjoint x) := by
  simp [adjoint]

/-- **The trace of the adjoint is the conjugate of the trace**: vertical reflection fixes the
trace and coefficient conjugation conjugates it. -/
@[simp]
theorem trace_adjoint (x : TLAlg R δ n) : trace R δ n (adjoint x) = star (trace R δ n x) := by
  simp [adjoint]

end Adjoint

end TLAlg

namespace TemperleyLieb

variable {R : Type u} [CommRing R] [StarRing R] {δ : R} [hδ : Fact (IsSelfAdjoint δ)] {n : ℕ}

/-- **The analytic adjoint is the diagram adjoint**: the comparison map sends the adjoint `x⋆` of
the presented algebra to the diagram adjoint of the image of `x`. Both are additive,
product-reversing, conjugate-linear and unital and fix every generator, so they agree by
`TauCeti.TemperleyLieb.star_unique`. -/
@[simp]
theorem toTLAlg_star (x : TemperleyLieb R δ n) :
    toTLAlg R δ n (star x) = TLAlg.adjoint (toTLAlg R δ n x) := by
  have h := star_unique (f := fun x ↦ (presentedTLEquiv R δ n).symm
      (TLAlg.adjoint (toTLAlg R δ n x)))
    (fun x y ↦ by simp) (fun x y ↦ by simp) (fun r x ↦ by simp) (by simp) (fun i ↦ by simp)
  have hx : (presentedTLEquiv R δ n).symm (TLAlg.adjoint (toTLAlg R δ n x)) = star x :=
    congrFun h x
  rw [← hx, ← presentedTLEquiv_apply, AlgEquiv.apply_symm_apply]

/-- **The Hermitian trace form is the conjugated diagram pairing**: for every Markov trace `tr`,
`tr n (x⋆ * y)` is the diagrammatic trace of `star (κ x) * y` on the images of `x` and `y`. -/
theorem IsMarkovTrace.traceSesqForm_eq_trace_adjoint_mul
    {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R} (htr : IsMarkovTrace R δ tr)
    (x y : TemperleyLieb R δ n) :
    (tr n).traceSesqForm x y =
      TLAlg.trace R δ n (TLAlg.adjoint (toTLAlg R δ n x) * toTLAlg R δ n y) := by
  rw [LinearMap.traceSesqForm_apply, ← toTLAlg_star, ← map_mul,
    ← LinearMap.congr_fun (congrFun (isMarkovTrace_trace_comp_toTLAlg.unique htr) n)]
  rfl

end TemperleyLieb

namespace TLAlg

variable {R : Type u} [CommRing R] [StarRing R] {δ : R} [hδ : Fact (IsSelfAdjoint δ)] {n : ℕ}

/-- **The diagram adjoint is the transported analytic adjoint**:
`adjoint = presentedTLEquiv ∘ star ∘ presentedTLEquiv⁻¹`. -/
theorem adjoint_eq (x : TLAlg R δ n) :
    adjoint x = TemperleyLieb.presentedTLEquiv R δ n
      (star ((TemperleyLieb.presentedTLEquiv R δ n).symm x)) := by
  rw [TemperleyLieb.presentedTLEquiv_apply, TemperleyLieb.toTLAlg_star,
    ← TemperleyLieb.presentedTLEquiv_apply, AlgEquiv.apply_symm_apply]

end TLAlg

end TauCeti
