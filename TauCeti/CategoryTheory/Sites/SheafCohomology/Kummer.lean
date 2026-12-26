/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import TauCeti.Algebra.Group.PowerClassGroup.Basic
import TauCeti.Algebra.Exact.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence

/-!
# Kummer sequences in sheaf cohomology

Let `0 ⟶ F ⟶ G ⟶ G ⟶ 0` be a short exact sequence of abelian sheaves on a site,
with second map multiplication by `n`. For every `q : ℕ`, `kummer_sequence` gives

`1 → A/Aⁿ → H^(q+1)(F) → B[n] → 1`

in multiplicative notation, given identifications of `A` with `H^q(G)` and of `B` with
`H^(q+1)(G)`. Here `A/Aⁿ` is the group of power classes `TauCeti.powerClassQuotient A n`.
The map `kummerBoundary` sends the class of a representative to its connecting class.
The map `kummerProj` is induced by the inclusion of the kernel.
If `B[n]` is trivial, `kummerBoundaryMulEquiv` is the isomorphism `A/Aⁿ ≃* H^(q+1)(F)`.

For the Kummer sequence of the sheaf of units, the end groups in degree one are
units modulo powers and Picard group torsion, once the cohomology groups of units
are identified. See the Stacks Project, Section 59.28 (03PK).
-/

public noncomputable section

open CategoryTheory Function

namespace CategoryTheory.Sheaf.H

universe u v w w'

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]
  {F G : Sheaf J AddCommGrpCat.{w}}

/-- In multiplicative coordinates, the map induced by `n` times the identity raises
cohomology classes to the `n`-th power. -/
lemma powMonoidHom_comp_eq_comp_map_nsmul_id {A : Type*} [CommMonoid A] {q : ℕ}
    (a : Multiplicative (H G q) →* A) (n : ℕ) :
    (powMonoidHom n).comp a =
      a.comp (AddMonoidHom.toMultiplicative (map (n • 𝟙 G) q)) := by
  ext x
  simp [AddMonoidHom.coe_toMultiplicative, map_pow]

variable {A B : Type*} [CommGroup A] [CommGroup B] {n : ℕ}
  {f : F ⟶ G} {g : G ⟶ G} {wfg : f ≫ g = 0}

variable (hs : (ShortComplex.mk f g wfg).ShortExact) (hg : g = n • 𝟙 G)
  (hf : f ≫ (n • 𝟙 G) = 0) (q : ℕ)

variable {M : Type*}

private def kummerBoundaryAux [MulOneClass M] (a : M ≃* Multiplicative (H G q)) :
    M →* Multiplicative (H F (q + 1)) :=
  (AddMonoidHom.toMultiplicative (δ hs q (q + 1) rfl)).comp a.toMonoidHom

private lemma kummerBoundaryAux_comp_symm [MulOneClass M] (a : M ≃* Multiplicative (H G q)) :
    (kummerBoundaryAux hs q a).comp a.symm.toMonoidHom =
      (MulEquiv.refl _).toMonoidHom.comp
        (AddMonoidHom.toMultiplicative (δ hs q (q + 1) rfl)) := by
  simp [kummerBoundaryAux, MonoidHom.comp_assoc]

include hg in
private lemma mulExact_pow_kummerBoundaryAux [CommMonoid M] (a : M ≃* Multiplicative (H G q)) :
    MulExact (powMonoidHom n) (kummerBoundaryAux hs q a) :=
  MulExact.of_ladder_mulEquiv_of_mulExact a.symm a.symm (MulEquiv.refl _)
    (f₁₂ := AddMonoidHom.toMultiplicative (map g q))
    (by rw [hg]; exact powMonoidHom_comp_eq_comp_map_nsmul_id a.symm.toMonoidHom n)
    (kummerBoundaryAux_comp_symm hs q a) (exact_map_δ hs q (q + 1) rfl).toMultiplicative

variable (a : A ≃* Multiplicative (H G q))

/-- The connecting map on `H^q(G)` descends to the group of `n`-th power classes of `A`. -/
def kummerBoundary : TauCeti.powerClassQuotient A n →* Multiplicative (H F (q + 1)) :=
  TauCeti.powerClassLift (kummerBoundaryAux hs q a)
    (mulExact_pow_kummerBoundaryAux hs hg q a).apply_apply_eq_one

/-- On representatives the Kummer boundary agrees with the connecting map. -/
@[simp]
lemma kummerBoundary_mk (x : A) :
    kummerBoundary hs hg q a (QuotientGroup.mk x) = .ofAdd (δ hs q (q + 1) rfl (a x).toAdd) := by
  simp only [kummerBoundary, TauCeti.powerClassLift_mk, kummerBoundaryAux, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, AddMonoidHom.coe_toMultiplicative, Function.comp_apply]

/-- The connecting map is injective on the group of `n`-th power classes. -/
lemma kummerBoundary_injective : Function.Injective (kummerBoundary hs hg q a) := by
  rw [kummerBoundary]
  exact (mulExact_pow_kummerBoundaryAux hs hg q a).injective_powerClassLift

private def kummerProjAux [MulOneClass M] (b : M ≃* Multiplicative (H G q)) :
    Multiplicative (H F q) →* M :=
  b.symm.toMonoidHom.comp (AddMonoidHom.toMultiplicative (map f q))

include hs hg in
private lemma mulExact_kummerProjAux_pow [CommMonoid M] (b : M ≃* Multiplicative (H G q)) :
    MulExact (kummerProjAux (f := f) q b) (powMonoidHom n) := by
  subst g
  exact MulExact.of_ladder_mulEquiv_of_mulExact (MulEquiv.refl _) b.symm b.symm
    (f₁₂ := AddMonoidHom.toMultiplicative (map f q))
    (by simp [kummerProjAux])
    (powMonoidHom_comp_eq_comp_map_nsmul_id b.symm.toMonoidHom n)
    (exact_map_map hs q).toMultiplicative

variable (b : B ≃* Multiplicative (H G q))

include hf in
private lemma kummerProjAux_mem_ker (x : Multiplicative (H F q)) :
    kummerProjAux (f := f) q b x ∈ (powMonoidHom n).ker := by
  rw [MonoidHom.mem_ker, kummerProjAux, ← MonoidHom.comp_apply, ← MonoidHom.comp_assoc,
    powMonoidHom_comp_eq_comp_map_nsmul_id]
  simp only [MonoidHom.comp_apply, AddMonoidHom.coe_toMultiplicative, Function.comp_apply,
    toAdd_ofAdd, ← map_comp_apply, hf]
  simp [map_apply]

/-- A map annihilated by multiplication by `n` induces a map into `n`-torsion in every degree. -/
def kummerProj : Multiplicative (H F q) →* (powMonoidHom (α := B) n).ker :=
  (kummerProjAux (f := f) q b).codRestrict _ (kummerProjAux_mem_ker hf q b)

/-- The value of the projection in `B`, read through the identification of `B`. -/
@[simp]
lemma coe_kummerProj (y : Multiplicative (H F q)) :
    (kummerProj hf q b y : B) = b.symm (.ofAdd (map f q y.toAdd)) := by
  simp only [kummerProj, MonoidHom.codRestrict_apply, kummerProjAux, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, AddMonoidHom.coe_toMultiplicative, Function.comp_apply]

include hs in
/-- When multiplication by `n` is locally surjective, the projection from cohomology of its
kernel is onto the `n`-torsion in every degree, including degree zero. -/
lemma kummerProj_surjective :
    Surjective (kummerProj (f := f) (n := n) (hg ▸ wfg) q b) := by
  rw [kummerProj]
  exact (mulExact_kummerProjAux_pow hs hg q b).surjective_codRestrict_ker

private lemma mulExact_kummerBoundaryAux_kummerProjAux
    (b : B ≃* Multiplicative (H G (q + 1))) :
    MulExact (kummerBoundaryAux hs q a) (kummerProjAux (f := f) (q + 1) b) :=
  MulExact.of_ladder_mulEquiv_of_mulExact a.symm (MulEquiv.refl _) b.symm
    (kummerBoundaryAux_comp_symm hs q a) (by simp [kummerProjAux])
    (exact_δ_map hs q (q + 1) rfl).toMultiplicative

/-- For a short exact sequence with second map multiplication by `n`, the boundary
and projection give a short exact sequence `1 → A/Aⁿ → H^(q+1)(F) → B[n] → 1`. -/
theorem kummer_sequence (b : B ≃* Multiplicative (H G (q + 1))) :
    Function.Injective (kummerBoundary hs hg q a) ∧
      MulExact (kummerBoundary hs hg q a) (kummerProj (f := f) (n := n) (hg ▸ wfg) (q + 1) b) ∧
      Surjective (kummerProj (f := f) (n := n) (hg ▸ wfg) (q + 1) b) := by
  rw [kummerBoundary, kummerProj]
  exact (mulExact_pow_kummerBoundaryAux hs hg q a).powerClassLift_shortExact
    (mulExact_kummerBoundaryAux_kummerProjAux hs q a b) (mulExact_kummerProjAux_pow hs hg (q + 1) b)

variable (b' : B ≃* Multiplicative (H G (q + 1))) [Subsingleton (powMonoidHom (α := B) n).ker]

include b' in
/-- If `B` has trivial `n`-torsion, the Kummer boundary is bijective. -/
lemma kummerBoundary_bijective : Bijective (kummerBoundary hs hg q a) :=
  ⟨kummerBoundary_injective hs hg q a, fun y ↦
    ((kummer_sequence hs hg q a b').2.1 y).mp (Subsingleton.elim _ _)⟩

/-- If `B` has trivial `n`-torsion, the Kummer boundary as an isomorphism `A/Aⁿ ≃* H^(q+1)(F)`. -/
def kummerBoundaryMulEquiv : TauCeti.powerClassQuotient A n ≃* Multiplicative (H F (q + 1)) :=
  .ofBijective _ (kummerBoundary_bijective hs hg q a b')

/-- The isomorphism is the Kummer boundary. -/
lemma kummerBoundaryMulEquiv_apply (x : TauCeti.powerClassQuotient A n) :
    kummerBoundaryMulEquiv hs hg q a b' x = kummerBoundary hs hg q a x :=
  MulEquiv.ofBijective_apply _ _ x

/-- The inverse isomorphism cancels the Kummer boundary. -/
@[simp↓]
lemma kummerBoundaryMulEquiv_symm_kummerBoundary (x : TauCeti.powerClassQuotient A n) :
    (kummerBoundaryMulEquiv hs hg q a b').symm (kummerBoundary hs hg q a x) = x := by
  rw [← kummerBoundaryMulEquiv_apply hs hg q a b', MulEquiv.symm_apply_apply]

/-- The Kummer boundary cancels the inverse isomorphism. -/
@[simp↓]
lemma kummerBoundary_kummerBoundaryMulEquiv_symm (y : Multiplicative (H F (q + 1))) :
    kummerBoundary hs hg q a ((kummerBoundaryMulEquiv hs hg q a b').symm y) = y := by
  rw [← kummerBoundaryMulEquiv_apply hs hg q a b', MulEquiv.apply_symm_apply]

/-- The inverse isomorphism sends the connecting class of `x` to the power class of `x`. -/
@[simp↓]
lemma kummerBoundaryMulEquiv_symm_δ (x : A) :
    (kummerBoundaryMulEquiv hs hg q a b').symm (.ofAdd (δ hs q (q + 1) rfl (a x).toAdd)) =
      QuotientGroup.mk x := by
  rw [← kummerBoundary_mk hs hg q a, kummerBoundaryMulEquiv_symm_kummerBoundary]

end CategoryTheory.Sheaf.H
