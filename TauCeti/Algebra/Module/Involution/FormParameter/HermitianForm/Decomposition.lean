/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Involution.FormParameter.HermitianForm.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.SetTheory.Cardinal.Order

/-!
# Hermitian forms on free modules, direct sums and retracts

Let `Λ` be a form parameter on `Q` for a module with involution `J` on `M` over a ring `R`. This
file computes the group of `Λ`-hermitian forms on a free module, on a direct sum and on a retract.

On a free module with a linearly ordered basis `b`, a form is freely determined by its values
`q (b i)` in `Q` and by the values `φ (b i, b j)` in `M` of its pairing for `i < j`. For the basis
`1` of `R` this gives `Q`: the group underlying a form parameter is its group of forms on `R`. On a
direct sum, a form consists of a form on each summand and an arbitrary pairing between them, so
that the functor of hermitian forms is quadratic with cross-effect the pairings. The forms on a
retract are the image of an idempotent, which reduces projective modules to free ones.

When `Λ.transfer` is surjective, every form on a projective module is the form of a pairing. For the
quadratic form parameter this compares the definition of a quadratic form by a refinement with its
definition as a class of pairings; for the even form parameter it says that the even forms are the
sums `ψ + ψᵀ`.

## Main definitions

In the namespace `TauCeti.ModuleWithInvolution.FormParameter.HermitianForm`:

* `unitEquiv`: the forms on `R` are `Q`.
* `basisEquiv`: the forms on a free module.
* `prodEquiv`: the forms on a direct sum.
* `retractEquiv`: the forms on a retract.

## Main results

* `ofPairing_surjective`: when `Λ.transfer` is surjective, every form on a projective module is the
  form of a pairing.
* `exists_pairing_even_eq_iff`: the even forms on a projective module are the sums `ψ + ψᵀ`.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus,
  W. Steimle, *Hermitian K-theory for stable ∞-categories I: Foundations*, Definition 4.2.26 and
  the discussion following it.
* M. Schlichting, *Higher K-theory of forms I. From rings to exact categories*, J. Inst. Math.
  Jussieu 20 (2021), 1205–1273, Lemma A.16.
-/

public section

namespace TauCeti.ModuleWithInvolution.FormParameter.HermitianForm

variable {R M Q : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  {J : ModuleWithInvolution R M} [AddCommMonoid Q] {Λ : J.FormParameter Q}
  {P P' : Type*} [AddCommMonoid P] [Module R P] [AddCommMonoid P'] [Module R P']

/-! ### Forms on the ring -/

variable (Λ) in
/-- The hermitian forms on `R` with values in `Λ` are the elements of `Λ`: a form corresponds to its
value at `1`. -/
def unitEquiv : Λ.HermitianForm R ≃+ Q where
  toFun h := h 1
  invFun x :=
    { pairing := LinearMap.toSpanSingleton R _ <|
        FormDual.ofLinearMap J (LinearMap.toSpanSingleton R M (Λ.restriction x))
      toFun r := Λ.action r x
      formTranspose_pairing := by ext; simp
      map_smul' r s := by simp
      map_add' r s := by
        rw [add_comm r, action_add_apply, add_comm (Λ.action s x)]
        simp
      restriction_toFun' r := by simp [diagonalAction_apply] }
  left_inv h := by
    ext r
    · simp [← _root_.map_smul]
    · simp [← map_smul]
  right_inv x := by simp
  map_add' _ _ := by simp

@[simp]
theorem unitEquiv_apply (h : Λ.HermitianForm R) : unitEquiv Λ h = h 1 :=
  (rfl)

@[simp]
theorem unitEquiv_symm_apply (x : Q) (r : R) : (unitEquiv Λ).symm x r = Λ.action r x :=
  (rfl)

@[simp]
theorem pairing_unitEquiv_symm (x : Q) (r s : R) :
    ((unitEquiv Λ).symm x).pairing r s = s • J.secondAction r (Λ.restriction x) := by
  simp [unitEquiv]

/-! ### Forms on a free module -/

section Basis

variable {ι : Type*} (b : Module.Basis ι R P)

/-- Two hermitian forms on a free module are equal if they agree on the basis vectors, and their
pairings agree on the pairs of distinct basis vectors in increasing order. -/
theorem ext_basis [LinearOrder ι] {h h' : Λ.HermitianForm P} (hq : ∀ i, h (b i) = h' (b i))
    (hp : ∀ i j, i < j → h.pairing (b i) (b j) = h'.pairing (b i) (b j)) : h = h' := by
  refine ext_of_span_eq_top (J.pairing_ext_basis b b fun i j ↦ ?_) b.span_eq ?_
  · rcases lt_trichotomy i j with hij | rfl | hij
    · exact hp i j hij
    · rw [← restriction_apply, ← restriction_apply, hq]
    · rw [← involution_pairing, hp j i hij, involution_pairing]
  · rintro _ ⟨i, rfl⟩
    exact hq i

/-- The diagonal pairing with prescribed values on the basis vectors, as a sum over coordinates. -/
private theorem pairingBasisEquiv_diagonal_apply [DecidableEq ι] (m : ι → M) (v w : P) :
    J.pairingBasisEquiv b b (fun i ↦ Pi.single i (m i)) v w =
      (b.repr v).sum fun i r ↦ b.repr w i • J.secondAction r (m i) := by
  suffices h : ∀ i, J.pairingBasisEquiv b b (fun i ↦ Pi.single i (m i)) (b i) w =
      b.repr w i • m i by
    conv_lhs => rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply]
    simp [Finsupp.sum, h]
  intro i
  conv_lhs => rw [← b.linearCombination_repr w, Finsupp.linearCombination_apply]
  simpa [Finsupp.sum, Pi.single_apply] using fun h ↦ by rw [h, zero_smul]

/-- The hermitian form with prescribed values on the basis vectors, for which distinct basis vectors
are orthogonal. -/
private noncomputable def diagonal [DecidableEq ι] (x : ι → Q) : Λ.HermitianForm P where
  pairing := J.pairingBasisEquiv b b fun i ↦ Pi.single i (Λ.restriction (x i))
  toFun v := (b.repr v).sum fun i r ↦ Λ.action r (x i)
  formTranspose_pairing := J.pairing_ext_basis b b fun i j ↦ by
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, hij.symm]
  map_smul' r v := by
    rw [_root_.map_smul, Finsupp.sum_smul_index' (by simp), map_finsuppSum]
    simp
  map_add' v w := by
    classical
    have hv := Finset.subset_union_left (s₁ := (b.repr v).support) (s₂ := (b.repr w).support)
    have hw := Finset.subset_union_right (s₁ := (b.repr v).support) (s₂ := (b.repr w).support)
    have hvw : (b.repr (v + w)).support ⊆ (b.repr v).support ∪ (b.repr w).support := by
      simpa using Finsupp.support_add
    -- Write all four sums over the union of the supports of `v` and `w`.
    rw [pairingBasisEquiv_diagonal_apply, Finsupp.sum_of_support_subset _ hvw _ (by simp),
      Finsupp.sum_of_support_subset _ hw _ (by simp),
      Finsupp.sum_of_support_subset (b.repr v) hv (fun i r ↦ Λ.action r (x i)) (by simp),
      Finsupp.sum_of_support_subset _ hv _ (by simp), _root_.map_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [_root_.map_add, _root_.add_apply, add_comm (b.repr v i), action_add_apply,
      add_comm (Λ.action (b.repr w i) _)]
  restriction_toFun' v := by
    rw [pairingBasisEquiv_diagonal_apply, map_finsuppSum]
    simp [diagonalAction_apply, Finsupp.sum]

variable [LinearOrder ι]

variable (Λ) in
/-- **Diagonal and cross-effect decomposition.** A hermitian form on a free module is freely
determined by its values in `Q` on the basis vectors and the values in `M` of its pairing on the
pairs of distinct basis vectors in increasing order. -/
noncomputable def basisEquiv :
    Λ.HermitianForm P ≃+ (ι → Q) × ({p : ι × ι // p.fst < p.snd} → M) where
  toFun h := (fun i ↦ h (b i), fun p ↦ h.pairing (b p.val.fst) (b p.val.snd))
  invFun x := diagonal b x.fst +
    ofPairing Λ (J.pairingBasisEquiv b b fun i j ↦ if hij : i < j then x.snd ⟨(i, j), hij⟩ else 0)
  left_inv h := by
    refine ext_basis b (fun i ↦ ?_) fun i j hij ↦ ?_
    · simp [diagonal]
    · simp [diagonal, hij, hij.ne', hij.not_gt]
  right_inv x := by
    ext p
    · simp [diagonal]
    · simp [diagonal, p.property, p.property.ne', p.property.not_gt]
  map_add' _ _ := by ext <;> simp

@[simp]
theorem basisEquiv_apply_fst (h : Λ.HermitianForm P) (i : ι) :
    (basisEquiv Λ b h).fst i = h (b i) :=
  (rfl)

@[simp]
theorem basisEquiv_apply_snd (h : Λ.HermitianForm P) (p : {p : ι × ι // p.fst < p.snd}) :
    (basisEquiv Λ b h).snd p = h.pairing (b p.val.fst) (b p.val.snd) :=
  (rfl)

@[simp]
theorem basisEquiv_symm_apply_basis (x : (ι → Q) × ({p : ι × ι // p.fst < p.snd} → M)) (i : ι) :
    (basisEquiv Λ b).symm x (b i) = x.fst i := by
  rw [← basisEquiv_apply_fst, AddEquiv.apply_symm_apply]

theorem pairing_basisEquiv_symm_basis (x : (ι → Q) × ({p : ι × ι // p.fst < p.snd} → M))
    {i j : ι} (hij : i < j) :
    ((basisEquiv Λ b).symm x).pairing (b i) (b j) = x.snd ⟨(i, j), hij⟩ := by
  rw [← basisEquiv_apply_snd b _ ⟨(i, j), hij⟩, AddEquiv.apply_symm_apply]

end Basis

/-! ### Forms coming from a pairing -/

/-- If the transfer is surjective, as for the quadratic and even form parameters, then every
hermitian form on a projective module is the form of a pairing. -/
theorem ofPairing_surjective [Module.Projective R P] (hΛ : Function.Surjective Λ.transfer) :
    Function.Surjective (ofPairing Λ (P := P)) := by
  classical
  intro h
  let : LinearOrder P := linearOrderOfSTO WellOrderingRel
  obtain ⟨s, hs⟩ := Module.projective_def'.1 ‹Module.Projective R P›
  -- The pullback of `h` to the free module on `P` comes from an upper triangular pairing.
  let b : Module.Basis P R (P →₀ R) := Finsupp.basisSingleOne
  let h' := comap (Finsupp.linearCombination R id) h
  choose m hm using fun i ↦ hΛ (h' (b i))
  let ψ := J.pairingBasisEquiv b b fun i j ↦
    if i = j then m i else if i < j then h'.pairing (b i) (b j) else 0
  have hψ : ofPairing Λ ψ = h' := by
    refine ext_basis b (fun i ↦ ?_) fun i j hij ↦ ?_
    · simp [ψ, hm]
    · simp [ψ, hij, hij.ne, hij.ne', hij.not_gt]
  exact ⟨J.formDualMap s ∘ₗ ψ ∘ₗ s, by
    rw [← comap_ofPairing, hψ, ← AddMonoidHom.comp_apply, ← comap_comp, hs, comap_id,
      AddMonoidHom.id_apply]⟩

/-- The symmetric pairings on a projective module which underlie an even form are the sums of a
pairing and its transpose. -/
theorem exists_pairing_even_eq_iff {M : Type*} [AddCommGroup M] [Module R M]
    {J : ModuleWithInvolution R M} [Module.Projective R P] {φ : P →ₗ[R] J.FormDual P} :
    (∃ h : (even J).HermitianForm P, h.pairing = φ) ↔ ∃ ψ, ψ + J.formTranspose ψ = φ := by
  rw [(ofPairing_surjective (even_transfer_surjective J)).exists]
  simp

/-! ### Forms on a direct sum -/

/-- The hermitian forms on a direct sum: a form on each summand, and a pairing between them. -/
def prodEquiv :
    Λ.HermitianForm (P × P') ≃+
      Λ.HermitianForm P × Λ.HermitianForm P' × (P →ₗ[R] J.FormDual P') where
  toFun h := (comap (LinearMap.inl R P P') h, comap (LinearMap.inr R P P') h,
    J.formDualMap (LinearMap.inr R P P') ∘ₗ h.pairing ∘ₗ LinearMap.inl R P P')
  invFun x := comap (LinearMap.fst R P P') x.fst + comap (LinearMap.snd R P P') x.snd.fst +
    ofPairing Λ (J.formDualMap (LinearMap.snd R P P') ∘ₗ x.snd.snd ∘ₗ LinearMap.fst R P P')
  left_inv h := by
    have hid : LinearMap.inl R P P' ∘ₗ LinearMap.fst R P P' +
        LinearMap.inr R P P' ∘ₗ LinearMap.snd R P P' = LinearMap.id := by ext <;> simp
    conv_rhs => rw [← AddMonoidHom.id_apply _ h, ← comap_id, ← hid, comap_add]
    simp [comap_comp, LinearMap.comp_assoc]
  right_inv x := by
    ext <;> simp
  map_add' _ _ := by ext <;> simp

@[simp]
theorem prodEquiv_apply (h : Λ.HermitianForm (P × P')) :
    prodEquiv h = (comap (LinearMap.inl R P P') h, comap (LinearMap.inr R P P') h,
      J.formDualMap (LinearMap.inr R P P') ∘ₗ h.pairing ∘ₗ LinearMap.inl R P P') :=
  (rfl)

theorem prodEquiv_symm_apply
    (x : Λ.HermitianForm P × Λ.HermitianForm P' × (P →ₗ[R] J.FormDual P')) :
    prodEquiv.symm x =
      comap (LinearMap.fst R P P') x.fst + comap (LinearMap.snd R P P') x.snd.fst +
        ofPairing Λ (J.formDualMap (LinearMap.snd R P P') ∘ₗ x.snd.snd ∘ₗ LinearMap.fst R P P') :=
  (rfl)

/-! ### Forms on a retract -/

/-- The hermitian forms on a retract `P` of `P'`, with inclusion `i` and projection `p`, are the
image of the pullback along the idempotent `i ∘ p` of `P'`. -/
def retractEquiv (i : P →ₗ[R] P') (p : P' →ₗ[R] P) (hpi : p ∘ₗ i = LinearMap.id) :
    Λ.HermitianForm P ≃+ AddMonoidHom.mrange (comap (Λ := Λ) (i ∘ₗ p)) :=
  have hip : Function.LeftInverse (comap (Λ := Λ) i) (comap p) := fun h ↦ by
    rw [← AddMonoidHom.comp_apply, ← comap_comp, hpi, comap_id, AddMonoidHom.id_apply]
  (AddEquiv.ofLeftInverse' (comap p) hip).trans <| AddEquiv.addSubmonoidCongr <| by
    rw [comap_comp, AddMonoidHom.mrange_comp, AddMonoidHom.mrange_eq_top.2 hip.surjective,
      ← AddMonoidHom.mrange_eq_map]

@[simp]
theorem coe_retractEquiv_apply (i : P →ₗ[R] P') (p : P' →ₗ[R] P) (hpi : p ∘ₗ i = LinearMap.id)
    (h : Λ.HermitianForm P) : (retractEquiv i p hpi h : Λ.HermitianForm P') = comap p h :=
  (rfl)

@[simp]
theorem retractEquiv_symm_apply (i : P →ₗ[R] P') (p : P' →ₗ[R] P) (hpi : p ∘ₗ i = LinearMap.id)
    (h : AddMonoidHom.mrange (comap (Λ := Λ) (i ∘ₗ p))) :
    (retractEquiv i p hpi).symm h = comap i h :=
  (rfl)

end TauCeti.ModuleWithInvolution.FormParameter.HermitianForm
