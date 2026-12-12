/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Reversal
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Cocycle

/-!
# Commuting time directions and q-zero curvature

Let `σ` be an endomorphism of a ring `R` and let a group `G` act on a parameter type `τ`. A
time-transport cocycle for a family `A : τ → GL (Fin n) R` of matrix difference systems
`σ(Y) = A(t) Y` is a 1-cocycle `B : G → τ → GL (Fin n) R` satisfying the discrete `q`-Lax
equation `σ(B(g, t)) A(t) = A(g • t) B(g, t)`, giving a functor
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

open CategoryTheory Matrix

universe u

namespace TauCeti.MatrixDifferenceSystem

section TimeTransport

variable {R : Type u} [Semiring R]

/-- The discrete zero-curvature (`TimeSquare`) equation: `BjAfterI * Bi = BiAfterJ * Bj`. -/
def TimeSquare {n : ℕ} (Bi Bj BjAfterI BiAfterJ : GL (Fin n) R) : Prop :=
  BjAfterI * Bi = BiAfterJ * Bj

/-- A time-transport cocycle for `A : τ → GL (Fin n) R`: horizontal matrices forming an action
1-cocycle. -/
structure IsTimeTransport {G τ : Type*} [Group G] [MulAction G τ] {n : ℕ}
    (σ : R →+* R) (A : τ → GL (Fin n) R) (B : G → τ → GL (Fin n) R) : Prop where
  /-- Each transport matrix intertwines `A t` and `A (g • t)` via the `q`-Lax equation. -/
  horizontal : ∀ g t, (B g t).val.map σ * (A t).val = (A (g • t)).val * (B g t).val
  /-- Composition along group multiplication satisfies the action 1-cocycle identity. -/
  cocycle : IsActionCocycle B

/-- Functor `ActionCategory G τ ⥤ MatrixDifferenceSystem σ` attached to a time-transport cocycle.
Exposed so that `(hB.toFunctor.obj a).size` is definitionally `n`. -/
@[expose] def IsTimeTransport.toFunctor {G τ : Type*} [Group G] [MulAction G τ] {n : ℕ}
    {σ : R →+* R} {A : τ → GL (Fin n) R} {B : G → τ → GL (Fin n) R}
    (hB : IsTimeTransport σ A B) : ActionCategory G τ ⥤ MatrixDifferenceSystem σ where
  obj a := ⟨n, A a.back⟩
  map {a b} f :=
    let hf : f.hom • a.back = b.back := f.map_val
    homMk (B f.hom a.back).val (hf ▸ hB.horizontal f.hom a.back)
  map_id a := hom_ext <| by
    simp only [id_val, homMk_val]; exact congrArg Units.val (hB.cocycle.map_one a.back)
  map_comp {a b _} f g := hom_ext <| by
    have hf : f.hom • a.back = b.back := f.map_val
    simp only [comp_val, homMk_val, ActionCategory.comp_hom, ← hf, ← Units.val_mul]
    exact congrArg Units.val (hB.cocycle g.hom f.hom a.back)

@[simp]
theorem IsTimeTransport.toFunctor_obj {G τ : Type*} [Group G] [MulAction G τ] {n : ℕ}
    {σ : R →+* R} {A : τ → GL (Fin n) R} {B : G → τ → GL (Fin n) R}
    (hB : IsTimeTransport σ A B) (a : ActionCategory G τ) :
    hB.toFunctor.obj a = ⟨n, A a.back⟩ := (rfl)

@[simp]
theorem IsTimeTransport.toFunctor_map_val {G τ : Type*} [Group G] [MulAction G τ] {n : ℕ}
    {σ : R →+* R} {A : τ → GL (Fin n) R} {B : G → τ → GL (Fin n) R}
    (hB : IsTimeTransport σ A B) {a b : ActionCategory G τ} (f : a ⟶ b) :
    (hB.toFunctor.map f).val = (B f.hom a.back).val := by simp [IsTimeTransport.toFunctor]

private theorem horizontal_inv {n : ℕ} (σ : R →+* R) {A₁ A₂ u : GL (Fin n) R}
    (h : u.val.map σ * A₁.val = A₂.val * u.val) :
    (u⁻¹).val.map σ * A₂.val = A₁.val * (u⁻¹).val := by
  have hL : (u⁻¹).val.map σ * u.val.map σ = 1 := by
    rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  calc (u⁻¹).val.map σ * A₂.val
      = (u⁻¹).val.map σ * (A₂.val * u.val) * (u⁻¹).val := by simp [Matrix.mul_assoc]
    _ = ((u⁻¹).val.map σ * u.val.map σ) * A₁.val * (u⁻¹).val := by
        rw [← h]; simp only [Matrix.mul_assoc]
    _ = A₁.val * (u⁻¹).val := by rw [hL, Matrix.one_mul]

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
    exact horizontal_inv σ hstep
  | mul w₁ w₂ ih₁ ih₂ =>
    rw [freeWordTransport_mul, Units.val_mul, Matrix.map_mul, Matrix.mul_assoc, ih₂ t,
      ← Matrix.mul_assoc, ih₁ (FreeGroup.lift T w₂ t), Matrix.mul_assoc, map_mul,
      Equiv.Perm.coe_mul, Function.comp_apply]

private theorem existsUnique_timeTransport_of_surjective {ι G τ : Type*} [Group G] [MulAction G τ]
    {n : ℕ} (σ : R →+* R) (q : FreeGroup ι →* G) (hq : Function.Surjective q)
    (A : τ → GL (Fin n) R) (B : ι → τ → GL (Fin n) R) :
    (∃! C : G → τ → GL (Fin n) R, IsTimeTransport σ A C ∧ ∀ i t, C (q (FreeGroup.of i)) t = B i t) ↔
      (∀ i t, (B i t).val.map σ * (A t).val = (A (q (FreeGroup.of i) • t)).val * (B i t).val) ∧
        q.ker ≤ (generatorSemidirectHom (fun i ↦ MulAction.toPerm (q (FreeGroup.of i))) B).ker := by
  let T : ι → Equiv.Perm τ := fun i ↦ MulAction.toPerm (q (FreeGroup.of i))
  have hact : FreeGroup.lift T = (MulAction.toPermHom G τ).comp q :=
    FreeGroup.ext_hom _ _ fun _ ↦ rfl
  refine ⟨fun ⟨C, ⟨hC, hgen⟩, _⟩ ↦
      ⟨fun i t ↦ by simpa only [hgen] using hC.horizontal (q (.of i)) t,
      (existsUnique_isActionCocycle_of_surjective q hq B).mp ⟨C, ⟨hC.cocycle, hgen⟩,
        fun C' ⟨hC', hgen'⟩ ↦ funext₂ fun g t ↦ by
          rcases hq g with ⟨w, rfl⟩
          exact (isActionCocycle_comp_eq_freeWordTransport q hC' hgen' w t).trans
            (isActionCocycle_comp_eq_freeWordTransport q hC.cocycle hgen w t).symm⟩⟩,
    fun ⟨hhor, hker⟩ ↦ ?_⟩
  obtain ⟨C, ⟨hC, hgen⟩, huniq⟩ := (existsUnique_isActionCocycle_of_surjective q hq B).mpr hker
  refine ⟨C, ⟨⟨fun g t ↦ ?_, hC⟩, hgen⟩, fun C' ⟨hC', hgen'⟩ ↦ huniq C' ⟨hC'.cocycle, hgen'⟩⟩
  rcases hq g with ⟨w, rfl⟩
  have hword := freeWordTransport_horizontal σ T A B hhor w t
  rw [hact, MonoidHom.comp_apply, MulAction.toPermHom_apply, MulAction.toPerm_apply] at hword
  rwa [isActionCocycle_comp_eq_freeWordTransport q hC hgen w t]

/-- Time-transport cocycles on `PresentedGroup rels` extending generator data exist uniquely iff
generators are horizontal and every relator has trivial transport. -/
theorem existsUnique_presentedTimeTransport_iff {ι τ : Type*} {rels : Set (FreeGroup ι)}
    [MulAction (PresentedGroup rels) τ] {n : ℕ} (σ : R →+* R) (A : τ → GL (Fin n) R)
    (B : ι → τ → GL (Fin n) R) :
    (∃! C : PresentedGroup rels → τ → GL (Fin n) R,
        IsTimeTransport σ A C ∧ ∀ i t, C (PresentedGroup.of i) t = B i t) ↔
      (∀ i t, (B i t).val.map σ * (A t).val =
          (A (PresentedGroup.of (rels := rels) i • t)).val * (B i t).val) ∧
        ∀ r ∈ rels, ∀ t : τ, freeWordTransport
          (fun i ↦ MulAction.toPerm (PresentedGroup.of (rels := rels) i)) B r t = 1 := by
  have h1 := existsUnique_timeTransport_of_surjective σ (PresentedGroup.mk rels)
    QuotientGroup.mk_surjective A B
  have h2 := existsUnique_isActionCocycle_of_surjective (PresentedGroup.mk rels)
    QuotientGroup.mk_surjective (X := τ) B
  have hof (i : ι) :
      PresentedGroup.of (rels := rels) i = PresentedGroup.mk rels (FreeGroup.of i) := rfl
  have h3 := existsUnique_isActionCocycle_presentedGroup_iff (rels := rels) (X := τ) B
  simp only [hof] at h3 ⊢
  rw [h1, ← h2, h3]

/-- **Main criterion for commuting time directions**: a time-transport cocycle for
`Multiplicative (ι →₀ ℤ)` extending `B` exists uniquely iff generators satisfy the `q`-Lax
equations and `TimeSquare` holds for all generator pairs. -/
theorem existsUnique_commTimeTransport_iff {ι τ : Type*} [MulAction (Multiplicative (ι →₀ ℤ)) τ]
    {n : ℕ} (σ : R →+* R) (A : τ → GL (Fin n) R) (B : ι → τ → GL (Fin n) R) :
    (∃! C : Multiplicative (ι →₀ ℤ) → τ → GL (Fin n) R,
        IsTimeTransport σ A C ∧ ∀ i t, C (.ofAdd (Finsupp.single i 1)) t = B i t) ↔
      (∀ i t, (B i t).val.map σ * (A t).val =
          (A (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ)) • t)).val * (B i t).val) ∧
        ∀ i j t, TimeSquare (B i t) (B j t)
          (B j (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ)) • t))
          (B i (Multiplicative.ofAdd (Finsupp.single j (1 : ℤ)) • t)) := by
  have h1 := existsUnique_timeTransport_of_surjective σ (wordDisp (ι := ι)) wordDisp_surjective A B
  have h2 := existsUnique_isActionCocycle_of_surjective (wordDisp (ι := ι))
    wordDisp_surjective (X := τ) B
  simp only [wordDisp_of] at h1 h2
  rw [h1, ← h2, existsUnique_isActionCocycle_finsupp_iff]; rfl

/-- Finite-rank specialization of `existsUnique_commTimeTransport_iff` on `ℤ^r` (`ι → ℤ`). -/
theorem existsUnique_zpowTimeTransport_iff {ι τ : Type*} [Finite ι] [DecidableEq ι]
    [MulAction (Multiplicative (ι → ℤ)) τ] {n : ℕ} (σ : R →+* R) (A : τ → GL (Fin n) R)
    (B : ι → τ → GL (Fin n) R) :
    (∃! C : Multiplicative (ι → ℤ) → τ → GL (Fin n) R,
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
  let eqv : (Multiplicative (ι → ℤ) → τ → GL (Fin n) R) ≃
      (Multiplicative (ι →₀ ℤ) → τ → GL (Fin n) R) :=
    ⟨fun C g t ↦ C (e g) t, fun C g t ↦ C (e.symm g) t,
      fun _ ↦ funext₂ fun _ _ ↦ by simp, fun _ ↦ funext₂ fun _ _ ↦ by simp⟩
  have he_iff : (∃! C : Multiplicative (ι → ℤ) → τ → GL (Fin n) R,
        IsTimeTransport σ A C ∧ ∀ i t, C (.ofAdd (Pi.single i 1 : ι → ℤ)) t = B i t) ↔
      (∃! C : Multiplicative (ι →₀ ℤ) → τ → GL (Fin n) R,
        IsTimeTransport σ A C ∧ ∀ i t, C (.ofAdd (Finsupp.single i 1)) t = B i t) := by
    refine Equiv.existsUnique_congr eqv fun C ↦ ⟨fun ⟨hC, hg⟩ ↦
      ⟨⟨fun g t ↦ hC.horizontal (e g) t, hC.cocycle.comp e.toMonoidHom ⟨id, fun _ _ ↦ rfl⟩⟩,
        fun i t ↦ by simp only [eqv, Equiv.coe_fn_mk, he_gen, hg]⟩,
      fun ⟨hC, hg⟩ ↦
        ⟨⟨fun g t ↦ by
            simpa [eqv, MulAction.compHom_smul_def] using hC.horizontal (e.symm g) t,
          fun g₁ g₂ t ↦ by
            simpa [eqv, MulAction.compHom_smul_def] using hC.cocycle (e.symm g₁) (e.symm g₂) t⟩,
        fun i t ↦ by simpa [eqv, ← he_gen] using hg i t⟩⟩
  rw [he_iff, existsUnique_commTimeTransport_iff]
  simp only [MulAction.compHom_smul_def, MulEquiv.coe_toMonoidHom, he_gen]

/-- Word independence: under `q`-zero curvature, words with the same abelianized displacement in
`ι →₀ ℤ` yield equal time transport. -/
theorem freeWordTransport_eq_of_timeSquare {ι τ : Type*} [MulAction (Multiplicative (ι →₀ ℤ)) τ]
    {n : ℕ} (σ : R →+* R) (A : τ → GL (Fin n) R) (B : ι → τ → GL (Fin n) R)
    (hhor : ∀ i t, (B i t).val.map σ * (A t).val =
      (A (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ)) • t)).val * (B i t).val)
    (hsq : ∀ i j t, TimeSquare (B i t) (B j t)
      (B j (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ)) • t))
      (B i (Multiplicative.ofAdd (Finsupp.single j (1 : ℤ)) • t)))
    {w₁ w₂ : FreeGroup ι} (hw : wordDisp w₁ = wordDisp w₂) (t : τ) :
    freeWordTransport (fun i ↦ MulAction.toPerm (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))))
        B w₁ t =
      freeWordTransport (fun i ↦ MulAction.toPerm (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))))
        B w₂ t := by
  obtain ⟨C, ⟨hC, hgen⟩, _⟩ := (existsUnique_commTimeTransport_iff σ A B).mpr ⟨hhor, hsq⟩
  simpa only [wordDisp_of] using freeWordTransport_eq_of_eq_on_quotient (wordDisp (ι := ι))
    hC.cocycle (fun i x ↦ by simpa only [wordDisp_of] using hgen i x) hw t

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
  | nil => simp [partialWordTransport, pathOpenPartialHomeomorph, Matrix.map_one]
  | cons s L ih =>
    rw [pathOpenPartialHomeomorph, OpenPartialHomeomorph.trans_source] at ht
    rcases s with ⟨i, b⟩
    dsimp only [pathOpenPartialHomeomorph, partialWordTransport] at ht ⊢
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
        simpa only [Bool.cond_false] using horizontal_inv σ hstep'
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

end TimeTransport

section CommRing

variable {R : Type u} [CommRing R]

section GaugeAndReversal

/-- Time-dependent gauge transformation `σ(γ t) * A t * (γ t)⁻¹` of a system family `A`. -/
@[expose] def gaugeFamily {τ : Type*} {n : ℕ} (σ : R →+* R) (γ A : τ → GL (Fin n) R)
    (t : τ) : GL (Fin n) R :=
  GeneralLinearGroup.map σ (γ t) * A t * (γ t)⁻¹

/-- Time-dependent gauge transformations preserve time-transport cocycles. -/
theorem IsTimeTransport.gauge {G τ : Type*} [Group G] [MulAction G τ] {n : ℕ}
    {σ : R →+* R} {A : τ → GL (Fin n) R} {B : G → τ → GL (Fin n) R}
    (hB : IsTimeTransport σ A B) (γ : τ → GL (Fin n) R) :
    IsTimeTransport σ (gaugeFamily σ γ A) (gaugeCocycle γ B) where
  horizontal g t := by
    have hinv : ((γ t)⁻¹).val.map σ * (γ t).val.map σ = 1 := by
      rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    have h1 : (γ (g • t)).val.map σ * ((B g t).val.map σ * (((γ t)⁻¹).val.map σ *
        ((γ t).val.map σ * (A t).val))) =
        (γ (g • t)).val.map σ * (A (g • t)).val * (B g t).val := by
      rw [← Matrix.mul_assoc ((γ t)⁻¹.val.map σ), hinv, Matrix.one_mul, hB.horizontal g t,
        Matrix.mul_assoc]
    calc ((gaugeCocycle γ B g t).val.map σ) * (gaugeFamily σ γ A t).val
        = (γ (g • t)).val.map σ * ((B g t).val.map σ * (((γ t)⁻¹).val.map σ *
            ((γ t).val.map σ * (A t).val))) * (γ t)⁻¹.val := by
          simp [gaugeCocycle, gaugeFamily, Matrix.mul_assoc]
      _ = ((γ (g • t)).val.map σ * (A (g • t)).val * (B g t).val) * (γ t)⁻¹.val := by rw [h1]
      _ = (gaugeFamily σ γ A (g • t)).val * (gaugeCocycle γ B g t).val := by
          simp [gaugeCocycle, gaugeFamily, Matrix.mul_assoc]
  cocycle := hB.cocycle.gauge γ

/-- Natural isomorphism `hB.toFunctor ≅ (hB.gauge γ).toFunctor` from a time-dependent gauge. -/
def IsTimeTransport.gaugeNatIso {G τ : Type*} [Group G] [MulAction G τ] {n : ℕ}
    {σ : R →+* R} {A : τ → GL (Fin n) R} {B : G → τ → GL (Fin n) R}
    (hB : IsTimeTransport σ A B) (γ : τ → GL (Fin n) R) :
    hB.toFunctor ≅ (hB.gauge γ).toFunctor :=
  NatIso.ofComponents
    (fun a ↦ by exact (⟨n, A a.back⟩ : MatrixDifferenceSystem σ).gaugeIso (γ a.back))
    fun {a b} f ↦ hom_ext <| by
      have hf : f.hom • a.back = b.back := f.map_val
      dsimp only [IsTimeTransport.toFunctor, MatrixDifferenceSystem.gauge]
      simp only [comp_val, homMk_val, gaugeIso_hom_val]
      rw [← Units.val_mul, ← Units.val_mul, gaugeCocycle, hf, mul_assoc, mul_assoc, inv_mul_cancel,
        mul_one]

/-- Time-dependent gauges preserve the `TimeSquare` zero-curvature condition for commuting steps. -/
theorem timeSquare_gauge_iff {τ : Type*} {n : ℕ} (γ : τ → GL (Fin n) R)
    (Tᵢ Tⱼ : τ → τ) (Bᵢ Bⱼ : τ → GL (Fin n) R) (t : τ) (hcomm : Tᵢ (Tⱼ t) = Tⱼ (Tᵢ t)) :
    TimeSquare (γ (Tᵢ t) * Bᵢ t * (γ t)⁻¹) (γ (Tⱼ t) * Bⱼ t * (γ t)⁻¹)
        (γ (Tⱼ (Tᵢ t)) * Bⱼ (Tᵢ t) * (γ (Tᵢ t))⁻¹)
        (γ (Tᵢ (Tⱼ t)) * Bᵢ (Tⱼ t) * (γ (Tⱼ t))⁻¹) ↔
      TimeSquare (Bᵢ t) (Bⱼ t) (Bⱼ (Tᵢ t)) (Bᵢ (Tⱼ t)) := by
  simp only [TimeSquare, mul_assoc, inv_mul_cancel_left, hcomm]
  refine ⟨fun h ↦ by simpa [mul_assoc] using congrArg (fun M ↦ (γ (Tⱼ (Tᵢ t)))⁻¹ * M * γ t) h,
    fun h ↦ by rw [← mul_assoc _ _ (γ t)⁻¹, h, mul_assoc]⟩

/-- Spatial reversal of a system family: `A(t) ↦ σ⁻¹(A t)⁻¹`. -/
@[expose] def reverseFamily {τ : Type*} {n : ℕ} (σ : R ≃+* R) (A : τ → GL (Fin n) R)
    (t : τ) : GL (Fin n) R :=
  (GeneralLinearGroup.map (σ.symm : R →+* R) (A t))⁻¹

/-- Reversal preserves time-transport cocycles with the exact same transport matrices `B`. -/
theorem isTimeTransport_reverse_iff {G τ : Type*} [Group G] [MulAction G τ] {n : ℕ}
    (σ : R ≃+* R) (A : τ → GL (Fin n) R) (B : G → τ → GL (Fin n) R) :
    IsTimeTransport (σ.symm : R →+* R) (reverseFamily σ A) B ↔
      IsTimeTransport (σ : R →+* R) A B :=
  ⟨fun h ↦ ⟨fun g t ↦ (isHorizontal_reverse_iff σ (A t) (A (g • t)) (B g t).val).mp
      (h.horizontal g t), h.cocycle⟩,
   fun h ↦ ⟨fun g t ↦ (isHorizontal_reverse_iff σ (A t) (A (g • t)) (B g t).val).mpr
      (h.horizontal g t), h.cocycle⟩⟩

/-- Post-composing the functor of a time-transport cocycle with spatial reversal recovers the
functor of the reversed family. -/
theorem IsTimeTransport.toFunctor_reverse {G τ : Type*} [Group G] [MulAction G τ] {n : ℕ}
    (σ : R ≃+* R) {A : τ → GL (Fin n) R} {B : G → τ → GL (Fin n) R}
    (hB : IsTimeTransport (σ : R →+* R) A B) :
    hB.toFunctor ⋙ reverse σ = ((isTimeTransport_reverse_iff σ A B).mpr hB).toFunctor :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun {a _} f ↦ hom_ext <| by
    simp only [comp_val, eqToHom_val, Functor.comp_map, IsTimeTransport.toFunctor_map_val,
      reverse_map_val]
    change (B f.hom a.back).val = (1 : Matrix (Fin n) (Fin n) R).submatrix (Fin.cast rfl) id *
      (B f.hom a.back).val * (1 : Matrix (Fin n) (Fin n) R).submatrix (Fin.cast rfl) id
    simp

/-- Spatial reversal commutes with time-dependent gauges. -/
theorem reverseFamily_gaugeFamily {τ : Type*} {n : ℕ} (σ : R ≃+* R)
    (γ A : τ → GL (Fin n) R) :
    reverseFamily σ (gaugeFamily (σ : R →+* R) γ A) =
      gaugeFamily (σ.symm : R →+* R) γ (reverseFamily σ A) := by
  ext t i j
  have hG : GeneralLinearGroup.map (σ.symm : R →+* R)
      (GeneralLinearGroup.map (σ : R →+* R) (γ t)) = γ t := by ext r c; simp
  have h : (GeneralLinearGroup.map (σ.symm : R →+* R)
        (GeneralLinearGroup.map (σ : R →+* R) (γ t) * A t * (γ t)⁻¹))⁻¹ =
      GeneralLinearGroup.map (σ.symm : R →+* R) (γ t) *
        (GeneralLinearGroup.map (σ.symm : R →+* R) (A t))⁻¹ * (γ t)⁻¹ := by
    simp [map_mul, map_inv, _root_.mul_inv_rev, hG, mul_assoc]
  exact congrArg (fun M : GL (Fin n) R ↦ M.val i j) h

/-- Over `RatFunc K` with `q`-rescaling, `reverseFamily` sends `A(t)` to `A(q⁻¹ z, t)⁻¹`. -/
theorem reverseFamily_rescale {K : Type u} [Field K] (q : Kˣ) {τ : Type*} {n : ℕ}
    (A : τ → GL (Fin n) (RatFunc K)) (t : τ) :
    reverseFamily (TauCeti.RatFunc.rescale q).toRingEquiv A t =
      (GeneralLinearGroup.map
        ((TauCeti.RatFunc.rescale q⁻¹).toRingEquiv : RatFunc K →+* RatFunc K) (A t))⁻¹ := by
  have hinv : (TauCeti.RatFunc.rescale q).symm = TauCeti.RatFunc.rescale q⁻¹ := by
    rw [← AlgEquiv.aut_inv, ← map_inv]
  have hsymm : (TauCeti.RatFunc.rescale q).toRingEquiv.symm =
      (TauCeti.RatFunc.rescale q⁻¹).toRingEquiv := by ext x; exact congrArg (· x) hinv
  rw [reverseFamily, hsymm]

end GaugeAndReversal

end CommRing

end TauCeti.MatrixDifferenceSystem
