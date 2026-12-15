/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Reversal
public import Mathlib.CategoryTheory.Action
public import TauCeti.GroupTheory.FreeGroup.WordTransport
public import TauCeti.Topology.OpenPartialHomeomorph.Path.Transport

/-!
# Commuting time directions and q-zero curvature

Let `σ` be an endomorphism of a ring `R` and let a group `G` act on a parameter type `τ`. A
time-transport cocycle for a family `A : τ → GL (Fin n) R` of matrix difference systems
`σ(Y) = A(t) Y` is an automorphy factor of `G` on `τ` with values in `GL (Fin n) R`
satisfying the discrete `q`-Lax equation `σ(B(g, t)) A(t) = A(g • t) B(g, t)`, giving a functor
`ActionCategory G τ ⥤ MatrixDifferenceSystem σ` (`IsTimeTransport.toFunctor`).

For commuting time generators indexed by `ι` (`Multiplicative (ι →₀ ℤ)` or, for finite `ι`,
`Multiplicative (ι → ℤ)`), extending generator transport matrices `Bᵢ(t)` to a global
time-transport cocycle is equivalent to the generator `q`-Lax equations together with the
`q`-zero-curvature square condition `TimeSquare` (`B j (Tᵢ t) * B i t = B i (Tⱼ t) * B j t`).
This yields descent along `PresentedGroup` relators, word independence, finite-path common-domain
formulations, time-dependent gauges, and compatibility with spatial reversal `A(z) ↦ A(q⁻¹ z)⁻¹`.

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*,
  Ann. of Math. (2) 160 (2004), 1141–1182.
* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. ENS 36 (2003), §1.1.
-/

public section

noncomputable section

open CategoryTheory Matrix TauCeti.AutomorphicBundles

universe u

namespace TauCeti.MatrixDifferenceSystem

section TimeTransport

variable {R : Type u} [Semiring R]

/-- An automorphy factor gives time transport for `A` when its matrices satisfy the
discrete `q`-Lax equation. -/
structure IsTimeTransport {G τ : Type*} [Monoid G] [MulAction G τ] {n : ℕ}
    (σ : R →+* R) (A : τ → GL (Fin n) R) (B : AutomorphyFactor G τ (GL (Fin n) R)) : Prop where
  /-- Each transport matrix intertwines `A t` and `A (g • t)` via the `q`-Lax equation. -/
  horizontal : ∀ g t, (B g t).val.map σ * (A t).val = (A (g • t)).val * (B g t).val

/-- Functor `ActionCategory G τ ⥤ MatrixDifferenceSystem σ` attached to a time-transport cocycle.
Exposed so that `(hB.toFunctor.obj a).size` is definitionally `n`. -/
@[expose] def IsTimeTransport.toFunctor {G τ : Type*} [Monoid G] [MulAction G τ] {n : ℕ}
    {σ : R →+* R} {A : τ → GL (Fin n) R} {B : AutomorphyFactor G τ (GL (Fin n) R)}
    (hB : IsTimeTransport σ A B) : ActionCategory G τ ⥤ MatrixDifferenceSystem σ where
  obj a := ⟨n, A a.back⟩
  map {a b} f :=
    let hf : f.hom • a.back = b.back := f.map_val
    homMk (B f.hom a.back).val (hf ▸ hB.horizontal f.hom a.back)
  map_id a := hom_ext <| by
    simp only [id_val, homMk_val]; exact congrArg Units.val (B.map_one a.back)
  map_comp {a b _} f g := hom_ext <| by
    have hf : f.hom • a.back = b.back := f.map_val
    simp only [comp_val, homMk_val, ActionCategory.comp_hom, ← hf, ← Units.val_mul]
    exact congrArg Units.val (B.map_mul g.hom f.hom a.back)

@[simp]
theorem IsTimeTransport.toFunctor_obj {G τ : Type*} [Monoid G] [MulAction G τ] {n : ℕ}
    {σ : R →+* R} {A : τ → GL (Fin n) R} {B : AutomorphyFactor G τ (GL (Fin n) R)}
    (hB : IsTimeTransport σ A B) (a : ActionCategory G τ) :
    hB.toFunctor.obj a = ⟨n, A a.back⟩ := (rfl)

@[simp]
theorem IsTimeTransport.toFunctor_map_val {G τ : Type*} [Monoid G] [MulAction G τ] {n : ℕ}
    {σ : R →+* R} {A : τ → GL (Fin n) R} {B : AutomorphyFactor G τ (GL (Fin n) R)}
    (hB : IsTimeTransport σ A B) {a b : ActionCategory G τ} (f : a ⟶ b) :
    (hB.toFunctor.map f).val = (B f.hom a.back).val := by simp [IsTimeTransport.toFunctor]

/-- Transport along any free-group word preserves the `q`-Lax horizontal equation. -/
theorem freeWordTransport_horizontal {ι τ : Type*} {n : ℕ} (σ : R →+* R)
    (T : ι → Equiv.Perm τ) (A : τ → GL (Fin n) R) (B : ι → τ → GL (Fin n) R)
    (hhor : ∀ i t, (B i t).val.map σ * (A t).val = (A (T i t)).val * (B i t).val)
    (w : FreeGroup ι) (t : τ) :
    (freeWordTransport T B w t).val.map σ * (A t).val =
      (A (FreeGroup.lift T w t)).val * (freeWordTransport T B w t).val := by
  induction w using FreeGroup.induction_on generalizing t with
  | one => simp [Matrix.map_one]
  | of i => simpa using hhor i t
  | inv_of i =>
    simp only [freeWordTransport_of_inv, map_inv]
    have hstep := hhor i ((T i)⁻¹ t)
    have hid : T i ((T i)⁻¹ t) = t := by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    rw [hid] at hstep
    exact horizontal_units_inv σ hstep
  | mul w₁ w₂ ih₁ ih₂ =>
    rw [freeWordTransport_mul, Units.val_mul, Matrix.map_mul, Matrix.mul_assoc, ih₂ t,
      ← Matrix.mul_assoc, ih₁ (FreeGroup.lift T w₂ t), Matrix.mul_assoc, map_mul,
      Equiv.Perm.coe_mul, Function.comp_apply]

/-- Time transport descends along a surjection from a free group exactly when the generators
are horizontal and the quotient kernel lies in the semidirect transport kernel. -/
theorem existsUnique_timeTransport_of_surjective {ι G τ : Type*} [Group G] [MulAction G τ]
    {n : ℕ} (σ : R →+* R) (q : FreeGroup ι →* G) (hq : Function.Surjective q)
    (A : τ → GL (Fin n) R) (B : ι → τ → GL (Fin n) R) :
    (∃! C : AutomorphyFactor G τ (GL (Fin n) R),
        IsTimeTransport σ A C ∧ ∀ i t, C (q (FreeGroup.of i)) t = B i t) ↔
      (∀ i t, (B i t).val.map σ * (A t).val = (A (q (FreeGroup.of i) • t)).val * (B i t).val) ∧
        q.ker ≤ (generatorSemidirectHom (fun i ↦ MulAction.toPerm (q (FreeGroup.of i))) B).ker := by
  let T : ι → Equiv.Perm τ := fun i ↦ MulAction.toPerm (q (FreeGroup.of i))
  have hdesc := existsUnique_automorphyFactor_of_surjective q hq B
  refine ⟨fun ⟨C, ⟨hC, hgen⟩, _⟩ ↦
      ⟨fun i t ↦ by simpa only [hgen] using hC.horizontal (q (.of i)) t,
      hdesc.mp ⟨C, hgen, fun C' hgen' ↦ ?_⟩⟩, fun ⟨hhor, hker⟩ ↦ ?_⟩
  · apply AutomorphyFactor.ext
    intro g t
    rcases hq g with ⟨w, rfl⟩
    rw [C'.apply_eq_freeWordTransport q hgen' w t, C.apply_eq_freeWordTransport q hgen w t]
  · obtain ⟨C, hgen, huniq⟩ := hdesc.mpr hker
    refine ⟨C, ⟨⟨fun g t ↦ ?_⟩, hgen⟩, fun C' h ↦ huniq C' h.2⟩
    rcases hq g with ⟨w, rfl⟩
    have hword := freeWordTransport_horizontal σ T A B hhor w t
    simp only [T, lift_toPerm_apply] at hword
    rwa [C.apply_eq_freeWordTransport q hgen w t]

/-- Time-transport cocycles on `PresentedGroup rels` extending generator data exist uniquely iff
generators are horizontal and every relator has trivial transport. -/
theorem existsUnique_presentedTimeTransport_iff {ι τ : Type*} {rels : Set (FreeGroup ι)}
    [MulAction (PresentedGroup rels) τ] {n : ℕ} (σ : R →+* R) (A : τ → GL (Fin n) R)
    (B : ι → τ → GL (Fin n) R) :
    (∃! C : AutomorphyFactor (PresentedGroup rels) τ (GL (Fin n) R),
        IsTimeTransport σ A C ∧ ∀ i t, C (PresentedGroup.of i) t = B i t) ↔
      (∀ i t, (B i t).val.map σ * (A t).val =
          (A (PresentedGroup.of (rels := rels) i • t)).val * (B i t).val) ∧
        ∀ r ∈ rels, ∀ t : τ, freeWordTransport
          (fun i ↦ MulAction.toPerm (PresentedGroup.of (rels := rels) i)) B r t = 1 := by
  have h1 := existsUnique_timeTransport_of_surjective σ (PresentedGroup.mk rels)
    QuotientGroup.mk_surjective A B
  have h2 := existsUnique_automorphyFactor_of_surjective (PresentedGroup.mk rels)
    QuotientGroup.mk_surjective (X := τ) B
  have h3 := existsUnique_automorphyFactor_presentedGroup_iff (rels := rels) (X := τ) B
  simp only [PresentedGroup.of_eq_mk_of] at h3 ⊢
  rw [h1, ← h2, h3]

/-- **Main criterion for commuting time directions**: a time-transport cocycle for
`Multiplicative (ι →₀ ℤ)` extending `B` exists uniquely iff generators satisfy the `q`-Lax
equations and `TimeSquare` holds for all generator pairs. -/
theorem existsUnique_commTimeTransport_iff {ι τ : Type*} [MulAction (Multiplicative (ι →₀ ℤ)) τ]
    {n : ℕ} (σ : R →+* R) (A : τ → GL (Fin n) R) (B : ι → τ → GL (Fin n) R) :
    (∃! C : AutomorphyFactor (Multiplicative (ι →₀ ℤ)) τ (GL (Fin n) R),
        IsTimeTransport σ A C ∧ ∀ i t, C (.ofAdd (Finsupp.single i 1)) t = B i t) ↔
      (∀ i t, (B i t).val.map σ * (A t).val =
          (A (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ)) • t)).val * (B i t).val) ∧
        ∀ i j t, TimeSquare (B i t) (B j t)
          (B j (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ)) • t))
          (B i (Multiplicative.ofAdd (Finsupp.single j (1 : ℤ)) • t)) := by
  have h1 := existsUnique_timeTransport_of_surjective σ (wordDisp (ι := ι)) wordDisp_surjective A B
  have h2 := existsUnique_automorphyFactor_of_surjective (wordDisp (ι := ι))
    wordDisp_surjective (X := τ) B
  simp only [wordDisp_of] at h1 h2
  rw [h1, ← h2, existsUnique_automorphyFactor_finsupp_iff]

/-- Finite-rank specialization of `existsUnique_commTimeTransport_iff` on `ℤ^r` (`ι → ℤ`). -/
theorem existsUnique_zpowTimeTransport_iff {ι τ : Type*} [Finite ι] [DecidableEq ι]
    [MulAction (Multiplicative (ι → ℤ)) τ] {n : ℕ} (σ : R →+* R) (A : τ → GL (Fin n) R)
    (B : ι → τ → GL (Fin n) R) :
    (∃! C : AutomorphyFactor (Multiplicative (ι → ℤ)) τ (GL (Fin n) R),
        IsTimeTransport σ A C ∧ ∀ i t, C (.ofAdd (Pi.single i 1 : ι → ℤ)) t = B i t) ↔
      (∀ i t, (B i t).val.map σ * (A t).val =
          (A (Multiplicative.ofAdd (Pi.single i 1 : ι → ℤ) • t)).val * (B i t).val) ∧
        ∀ i j t, TimeSquare (B i t) (B j t)
          (B j (Multiplicative.ofAdd (Pi.single i 1 : ι → ℤ) • t))
          (B i (Multiplicative.ofAdd (Pi.single j 1 : ι → ℤ) • t)) := by
  have := Fintype.ofFinite ι
  let e : Multiplicative (ι →₀ ℤ) ≃* Multiplicative (ι → ℤ) :=
    AddEquiv.toMultiplicative Finsupp.addEquivFunOnFinite
  let : MulAction (Multiplicative (ι →₀ ℤ)) τ := MulAction.compHom τ e.toMonoidHom
  have he_gen (i : ι) : e (.ofAdd (Finsupp.single i 1)) = .ofAdd (Pi.single i 1 : ι → ℤ) := by
    apply Multiplicative.toAdd.injective; ext j
    simp [e, Finsupp.addEquivFunOnFinite, Finsupp.equivFunOnFinite, Finsupp.single_apply,
      Pi.single_apply, eq_comm]
  let f₁ : τ →ₑ[e.toMonoidHom] τ := ⟨id, fun _ _ ↦ rfl⟩
  let f₂ : τ →ₑ[e.symm.toMonoidHom] τ := ⟨id, fun g t ↦ by
    simp only [id_eq, MulAction.compHom_smul_def, MulEquiv.coe_toMonoidHom, e.apply_symm_apply]⟩
  have hf₁ (t : τ) : f₁ t = t := rfl
  have hf₂ (t : τ) : f₂ t = t := rfl
  let eqv : AutomorphyFactor (Multiplicative (ι → ℤ)) τ (GL (Fin n) R) ≃
      AutomorphyFactor (Multiplicative (ι →₀ ℤ)) τ (GL (Fin n) R) :=
    { toFun := fun C ↦ C.comp e.toMonoidHom f₁
      invFun := fun C ↦ C.comp e.symm.toMonoidHom f₂
      left_inv := fun C ↦ AutomorphyFactor.ext fun g t ↦ by
        simp only [AutomorphyFactor.comp_apply]
        rw [hf₁, hf₂]
        simp only [MulEquiv.coe_toMonoidHom, e.apply_symm_apply]
      right_inv := fun C ↦ AutomorphyFactor.ext fun g t ↦ by
        simp only [AutomorphyFactor.comp_apply]
        rw [hf₂, hf₁]
        simp only [MulEquiv.coe_toMonoidHom, e.symm_apply_apply] }
  have happly (C : AutomorphyFactor (Multiplicative (ι → ℤ)) τ (GL (Fin n) R)) g t :
      eqv C g t = C (e g) t := by
    simp only [eqv, Equiv.coe_fn_mk, AutomorphyFactor.comp_apply]
    rw [hf₁]
    simp only [MulEquiv.coe_toMonoidHom]
  have he_iff : (∃! C : AutomorphyFactor (Multiplicative (ι → ℤ)) τ (GL (Fin n) R),
        IsTimeTransport σ A C ∧ ∀ i t, C (.ofAdd (Pi.single i 1 : ι → ℤ)) t = B i t) ↔
      (∃! C : AutomorphyFactor (Multiplicative (ι →₀ ℤ)) τ (GL (Fin n) R),
        IsTimeTransport σ A C ∧ ∀ i t, C (.ofAdd (Finsupp.single i 1)) t = B i t) := by
    refine Equiv.existsUnique_congr eqv fun C ↦ ⟨fun ⟨hC, hg⟩ ↦ ?_, fun ⟨hC, hg⟩ ↦ ?_⟩
    · exact ⟨⟨fun g t ↦ by
        simpa only [happly, MulAction.compHom_smul_def, MulEquiv.coe_toMonoidHom] using
          hC.horizontal (e g) t⟩, fun i t ↦ by simpa only [happly, he_gen] using hg i t⟩
    · exact ⟨⟨fun g t ↦ by
        simpa only [happly, MulAction.compHom_smul_def, MulEquiv.coe_toMonoidHom,
          e.apply_symm_apply] using hC.horizontal (e.symm g) t⟩,
        fun i t ↦ by simpa only [happly, he_gen] using hg i t⟩
  rw [he_iff, existsUnique_commTimeTransport_iff]
  simp only [MulAction.compHom_smul_def, MulEquiv.coe_toMonoidHom, he_gen]

/-- Transport along any partial-homeomorphism path preserves the `q`-Lax horizontal equation
on the path's source, assuming generator horizontality only on each `(T i).source`. -/
theorem partialWordTransport_horizontal {ι τ : Type*} [TopologicalSpace τ] {n : ℕ}
    (σ : R →+* R) (T : ι → OpenPartialHomeomorph τ τ) (A : τ → GL (Fin n) R)
    (B : ι → τ → GL (Fin n) R)
    (hhor : ∀ i, ∀ t ∈ (T i).source,
      (B i t).val.map σ * (A t).val = (A (T i t)).val * (B i t).val)
    (w : List (ι × Bool)) {t : τ} (ht : t ∈ (pathOpenPartialHomeomorph T w).source) :
    (partialWordTransport T B w t).val.map σ * (A t).val =
      (A (pathOpenPartialHomeomorph T w t)).val * (partialWordTransport T B w t).val := by
  induction w with
  | nil => simp [Matrix.map_one]
  | cons s L ih =>
    rw [pathOpenPartialHomeomorph_cons, OpenPartialHomeomorph.trans_source] at ht
    rcases s with ⟨i, b⟩
    simp only [pathOpenPartialHomeomorph_cons, partialWordTransport_cons] at ht ⊢
    have ihL := ih ht.1
    have hstep : (cond b (B i (pathOpenPartialHomeomorph T L t))
        (B i ((T i).symm (pathOpenPartialHomeomorph T L t)))⁻¹).val.map σ *
        (A (pathOpenPartialHomeomorph T L t)).val =
        (A (cond b (T i) (T i).symm (pathOpenPartialHomeomorph T L t))).val *
        (cond b (B i (pathOpenPartialHomeomorph T L t))
          (B i ((T i).symm (pathOpenPartialHomeomorph T L t)))⁻¹).val := by
      cases b
      · have hz := (T i).map_target ht.2
        have hTz := (T i).right_inv ht.2
        have hstep' := hhor i _ hz
        rw [hTz] at hstep'
        simpa only [Bool.cond_false] using horizontal_units_inv σ hstep'
      · simpa only [Bool.cond_true] using hhor i _ ht.2
    rw [OpenPartialHomeomorph.trans_apply, Units.val_mul, Matrix.map_mul, Matrix.mul_assoc, ihL,
      ← Matrix.mul_assoc, hstep, Matrix.mul_assoc]

/-- On an irreducible space, any finite set of signed generator words admits a nonempty open common
domain on which every partial word transport satisfies the `q`-Lax equation. -/
theorem partialWordTransport_horizontal_on_commonPathDomain {ι τ : Type*} [TopologicalSpace τ]
    [IrreducibleSpace τ] {n : ℕ} (σ : R →+* R) (T : ι → OpenPartialHomeomorph τ τ)
    (hTne : ∀ i, (T i).source.Nonempty) (A : τ → GL (Fin n) R) (B : ι → τ → GL (Fin n) R)
    (hhor : ∀ i, ∀ t ∈ (T i).source,
      (B i t).val.map σ * (A t).val = (A (T i t)).val * (B i t).val)
    (S : Finset (List (ι × Bool))) :
    IsOpen (commonPathDomain T S) ∧ (commonPathDomain T S).Nonempty ∧
      ∀ w ∈ S, ∀ t ∈ commonPathDomain T S,
        (partialWordTransport T B w t).val.map σ * (A t).val =
          (A (pathOpenPartialHomeomorph T w t)).val * (partialWordTransport T B w t).val :=
  ⟨isOpen_commonPathDomain T S, nonempty_commonPathDomain T hTne S, fun w hw _ ht ↦
    partialWordTransport_horizontal σ T A B hhor w (mem_commonPathDomain.mp ht w hw)⟩

/-- On an irreducible space, under generator `q`-Lax equations on `(T i).source`, pairwise
commutation, and `TimeSquare` on each overlap `((T i).trans (T j)).source ∩
((T j).trans (T i)).source`, every finite family of path words admits a nonempty open common
domain supporting both horizontality and word independence. -/
theorem exists_commonPathDomain_timeTransport {ι τ : Type*} [TopologicalSpace τ]
    [IrreducibleSpace τ] {n : ℕ} (σ : R →+* R) (T : ι → OpenPartialHomeomorph τ τ)
    (hTne : ∀ i, (T i).source.Nonempty) (A : τ → GL (Fin n) R) (B : ι → τ → GL (Fin n) R)
    (hhor : ∀ i, ∀ t ∈ (T i).source,
      (B i t).val.map σ * (A t).val = (A (T i t)).val * (B i t).val)
    (hcomm : ∀ i j, ∀ t ∈ ((T i).trans (T j)).source ∩ ((T j).trans (T i)).source,
      T j (T i t) = T i (T j t))
    (hsq : ∀ i j, ∀ t ∈ ((T i).trans (T j)).source ∩ ((T j).trans (T i)).source,
      TimeSquare (B i t) (B j t) (B j (T i t)) (B i (T j t)))
    (S : Finset (List (ι × Bool))) :
    ∃ U : Set τ, IsOpen U ∧ U.Nonempty ∧ U ⊆ commonPathDomain T S ∧
      (∀ w ∈ S, ∀ t ∈ U,
        (partialWordTransport T B w t).val.map σ * (A t).val =
          (A (pathOpenPartialHomeomorph T w t)).val * (partialWordTransport T B w t).val) ∧
      (∀ w₁ ∈ S, ∀ w₂ ∈ S,
        wordDisp (FreeGroup.mk w₁) = wordDisp (FreeGroup.mk w₂) →
        ∀ t ∈ U, pathOpenPartialHomeomorph T w₁ t = pathOpenPartialHomeomorph T w₂ t ∧
          partialWordTransport T B w₁ t = partialWordTransport T B w₂ t) := by
  obtain ⟨U, hUo, hUne, hUsub, hUeq⟩ :=
    exists_commonPathDomain_wordDisp_eq T hTne B hcomm hsq S
  exact ⟨U, hUo, hUne, hUsub, fun w hw _ ht ↦
    partialWordTransport_horizontal σ T A B hhor w (mem_commonPathDomain.mp (hUsub ht) w hw),
    hUeq⟩

section GaugeAndReversal

/-- Time-dependent gauge transformation `σ(γ t) * A t * (γ t)⁻¹` of a system family `A`. -/
def gaugeFamily {τ : Type*} {n : ℕ} (σ : R →+* R) (γ A : τ → GL (Fin n) R)
    (t : τ) : GL (Fin n) R :=
  ((⟨n, A t⟩ : MatrixDifferenceSystem σ).gauge (γ t)).matrix

/-- Evaluation formula for a time-dependent gauge transformation of a system family. -/
@[simp]
theorem gaugeFamily_apply {τ : Type*} {n : ℕ} (σ : R →+* R) (γ A : τ → GL (Fin n) R)
    (t : τ) :
    gaugeFamily σ γ A t = Units.map (RingHom.mapMatrix σ).toMonoidHom (γ t) * A t * (γ t)⁻¹ :=
  gauge_matrix _ _

/-- Time-dependent gauge transformations preserve time-transport cocycles. -/
theorem IsTimeTransport.gauge {G τ : Type*} [Monoid G] [MulAction G τ] {n : ℕ}
    {σ : R →+* R} {A : τ → GL (Fin n) R} {B : AutomorphyFactor G τ (GL (Fin n) R)}
    (hB : IsTimeTransport σ A B) (γ : τ → GL (Fin n) R) :
    IsTimeTransport σ (gaugeFamily σ γ A) (B.changeFrame γ) where
  horizontal g t := by
    let X : MatrixDifferenceSystem σ := ⟨n, A t⟩
    let Y : MatrixDifferenceSystem σ := ⟨n, A (g • t)⟩
    let f : X ⟶ Y := homMk (B g t).val (hB.horizontal g t)
    have h := ((X.gaugeIso (γ t)).inv ≫ f ≫ (Y.gaugeIso (γ (g • t))).hom).property
    -- The composite is between gauges of rank-`n` systems, so both indices reduce to `Fin n`.
    simpa only [X, Y, f, comp_val, homMk_val, gaugeIso_inv_val, gaugeIso_hom_val, gauge_matrix,
      gaugeFamily_apply, AutomorphyFactor.changeFrame_apply, Units.val_mul] using! h

/-- Spatial reversal of a system family: `A(t) ↦ σ⁻¹(A t)⁻¹`. -/
def reverseFamily {τ : Type*} {n : ℕ} (σ : R ≃+* R) (A : τ → GL (Fin n) R)
    (t : τ) : GL (Fin n) R :=
  reverseMatrix σ (A t)

/-- Evaluation formula for spatial reversal of a system family. -/
@[simp]
theorem reverseFamily_apply {τ : Type*} {n : ℕ} (σ : R ≃+* R) (A : τ → GL (Fin n) R)
    (t : τ) : reverseFamily σ A t = reverseMatrix σ (A t) := by
  rfl

/-- Reversal preserves time-transport cocycles with the exact same transport matrices `B`. -/
theorem isTimeTransport_reverse_iff {G τ : Type*} [Monoid G] [MulAction G τ] {n : ℕ}
    (σ : R ≃+* R) (A : τ → GL (Fin n) R) (B : AutomorphyFactor G τ (GL (Fin n) R)) :
    IsTimeTransport (σ.symm : R →+* R) (reverseFamily σ A) B ↔
      IsTimeTransport (σ : R →+* R) A B :=
  ⟨fun h ↦ ⟨fun g t ↦ (isHorizontal_reverse_iff σ (A t) (A (g • t)) (B g t).val).mp
      (by simpa only [reverseFamily_apply] using h.horizontal g t)⟩,
   fun h ↦ ⟨fun g t ↦ by
      simpa only [reverseFamily_apply] using
        (isHorizontal_reverse_iff σ (A t) (A (g • t)) (B g t).val).mpr (h.horizontal g t)⟩⟩

/-- Post-composing the functor of a time-transport cocycle with spatial reversal recovers the
functor of the reversed family. -/
theorem IsTimeTransport.toFunctor_reverse {G τ : Type*} [Monoid G] [MulAction G τ] {n : ℕ}
    (σ : R ≃+* R) {A : τ → GL (Fin n) R} {B : AutomorphyFactor G τ (GL (Fin n) R)}
    (hB : IsTimeTransport (σ : R →+* R) A B) :
    hB.toFunctor ⋙ reverse σ = ((isTimeTransport_reverse_iff σ A B).mpr hB).toFunctor :=
  CategoryTheory.Functor.hext
    (fun a ↦ by simp only [Functor.comp_obj, IsTimeTransport.toFunctor_obj, reverse_obj_eq,
      reverseFamily_apply])
    fun {a _} f ↦ heq_of_eq <| hom_ext <| by
      -- Both functors use the same coefficient matrix on arrows of the same size.
      simp only [Functor.comp_map, reverse_map_val, IsTimeTransport.toFunctor_map_val]
      rfl

/-- Spatial reversal commutes with time-dependent gauges. -/
theorem reverseFamily_gaugeFamily {τ : Type*} {n : ℕ} (σ : R ≃+* R)
    (γ A : τ → GL (Fin n) R) :
    reverseFamily σ (gaugeFamily (σ : R →+* R) γ A) =
      gaugeFamily (σ.symm : R →+* R) γ (reverseFamily σ A) := by
  funext t
  rw [reverseFamily_apply, gaugeFamily_apply, gaugeFamily_apply, reverseFamily_apply]
  exact reverse_gauge_matrix σ (γ t) (A t)

end GaugeAndReversal

/-- Natural isomorphism `hB.toFunctor ≅ (hB.gauge γ).toFunctor` from a time-dependent gauge. -/
def IsTimeTransport.gaugeNatIso {G τ : Type*} [Monoid G] [MulAction G τ] {n : ℕ}
    {σ : R →+* R} {A : τ → GL (Fin n) R} {B : AutomorphyFactor G τ (GL (Fin n) R)}
    (hB : IsTimeTransport σ A B) (γ : τ → GL (Fin n) R) :
    hB.toFunctor ≅ (hB.gauge γ).toFunctor :=
  NatIso.ofComponents
    -- Each object is the rank-`n` system at `a.back`; `gaugeFamily` is the matrix of its gauge.
    (fun a ↦ (⟨n, A a.back⟩ : MatrixDifferenceSystem σ).gaugeIso (γ a.back))
    fun {a b} f ↦ hom_ext <| by
      have hf : f.hom • a.back = b.back := f.map_val
      simp only [comp_val, IsTimeTransport.toFunctor_map_val, gaugeIso_hom_val]
      -- Both coordinates are matrices over `Fin n` by the definition of `toFunctor`.
      change (γ b.back * B f.hom a.back).val =
        (B.changeFrame γ f.hom a.back * γ a.back).val
      exact congrArg Units.val (by
        rw [AutomorphyFactor.changeFrame_apply, hf, mul_assoc, mul_assoc, inv_mul_cancel, mul_one])

/-- Over `RatFunc K` with `q`-rescaling, `reverseFamily` sends `A(t)` to `A(q⁻¹ z, t)⁻¹`. -/
theorem reverseFamily_rescale {K : Type u} [Field K] (q : Kˣ) {τ : Type*} {n : ℕ}
    (A : τ → GL (Fin n) (RatFunc K)) (t : τ) :
    reverseFamily (TauCeti.RatFunc.rescale q).toRingEquiv A t =
      (GeneralLinearGroup.map
        ((TauCeti.RatFunc.rescale q⁻¹).toRingEquiv : RatFunc K →+* RatFunc K) (A t))⁻¹ := by
  rw [reverseFamily_apply, reverseMatrix_eq, TauCeti.RatFunc.rescale_symm_toRingEquiv,
    GeneralLinearGroup.map]

end TimeTransport

end TauCeti.MatrixDifferenceSystem
