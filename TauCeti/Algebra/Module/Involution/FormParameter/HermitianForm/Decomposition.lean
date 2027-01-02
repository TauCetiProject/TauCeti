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
quadratic form parameter this says that every quadratic form, defined by a refinement, is
`ofPairing ψ` for some pairing `ψ`; the pairings with the same form are not determined here. The
pairings which underlie a form are then the sums `ψ + ψᵀ`.

## Main definitions

In the namespace `TauCeti.ModuleWithInvolution.FormParameter.HermitianForm`:

* `selfEquiv`: the forms on `R` are `Q`.
* `basisEquiv`: the forms on a free module.
* `prod`: the orthogonal sum of two forms.
* `prodEquiv`: the forms on a direct sum.
* `retractEquiv`: the forms on a retract.

## Main results

* `ofPairing_surjective`: when `Λ.transfer` is surjective, every form on a projective module is the
  form of a pairing.
* `exists_pairing_eq_iff_of_surjective`: in that case the pairings which underlie a form are the
  sums `ψ + ψᵀ`. For the even form parameter this is `exists_pairing_even_eq_iff`.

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
def selfEquiv : Λ.HermitianForm R ≃+ Q where
  toFun h := h 1
  invFun x :=
    { pairing := LinearMap.toSpanSingleton R _ <|
        FormDual.ofLinearMap J (LinearMap.toSpanSingleton R M (Λ.restriction x))
      toFun r := Λ.action r x
      formTranspose_pairing := by ext; simp
      apply_smul' r s := by simp
      apply_add' r s := by
        rw [add_comm r, action_add_apply, add_comm (Λ.action s x)]
        simp
      restriction_toFun' r := by simp [diagonalAction_apply] }
  left_inv h := by
    ext r
    · simp [← map_smul]
    · simp [← apply_smul]
  right_inv x := by simp
  map_add' _ _ := by simp

@[simp]
theorem selfEquiv_apply (h : Λ.HermitianForm R) : selfEquiv Λ h = h 1 :=
  (rfl)

@[simp]
theorem selfEquiv_symm_apply (x : Q) (r : R) : (selfEquiv Λ).symm x r = Λ.action r x :=
  (rfl)

@[simp]
theorem pairing_selfEquiv_symm (x : Q) (r s : R) :
    ((selfEquiv Λ).symm x).pairing r s = s • J.secondAction r (Λ.restriction x) := by
  simp [selfEquiv]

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
    · rw [← apply_pairing, hp j i hij, apply_pairing]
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
  conv_lhs => rw [← b.linearCombination_repr w, Finsupp.linearCombination_apply, map_finsuppSum,
    Finsupp.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp

/-- The hermitian form with prescribed values on the basis vectors, for which distinct basis vectors
are orthogonal. -/
private noncomputable def diagonal [DecidableEq ι] (x : ι → Q) : Λ.HermitianForm P where
  pairing := J.pairingBasisEquiv b b fun i ↦ Pi.single i (Λ.restriction (x i))
  toFun v := (b.repr v).sum fun i r ↦ Λ.action r (x i)
  formTranspose_pairing := J.pairing_ext_basis b b fun i j ↦ by
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, hij.symm]
  apply_smul' r v := by
    rw [map_smul, Finsupp.sum_smul_index' (by simp), map_finsuppSum]
    simp
  apply_add' v w := by
    classical
    let s := (b.repr v).support ∪ (b.repr w).support
    have hv : (b.repr v).support ⊆ s := Finset.subset_union_left
    have hw : (b.repr w).support ⊆ s := Finset.subset_union_right
    have hvw : (b.repr (v + w)).support ⊆ s := by simpa using Finsupp.support_add
    -- Write all four sums over the union `s` of the supports of `v` and `w`.
    have hq {u : P} (hu : (b.repr u).support ⊆ s) :
        ((b.repr u).sum fun i r ↦ Λ.action r (x i)) = ∑ i ∈ s, Λ.action (b.repr u i) (x i) :=
      Finsupp.sum_of_support_subset _ hu _ (by simp)
    have hφ : Λ.transfer (J.pairingBasisEquiv b b
          (fun i ↦ Pi.single i (Λ.restriction (x i))) v w) =
        ∑ i ∈ s, Λ.transfer (b.repr w i • J.secondAction (b.repr v i) (Λ.restriction (x i))) := by
      rw [pairingBasisEquiv_diagonal_apply, map_finsuppSum]
      exact Finsupp.sum_of_support_subset _ hv _ (by simp)
    simp only [hq hvw, hq hv, hq hw, hφ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_add, _root_.add_apply, add_comm (b.repr v i), action_add_apply,
      add_comm (Λ.action (b.repr w i) _)]
  restriction_toFun' v := by
    rw [pairingBasisEquiv_diagonal_apply, map_finsuppSum]
    simp [diagonalAction_apply, Finsupp.sum]

@[simp]
private theorem diagonal_apply_basis [DecidableEq ι] (x : ι → Q) (i : ι) :
    (diagonal b x : Λ.HermitianForm P) (b i) = x i := by
  simp [diagonal]

@[simp]
private theorem pairing_diagonal_basis [DecidableEq ι] (x : ι → Q) (i j : ι) :
    (diagonal b x : Λ.HermitianForm P).pairing (b i) (b j) =
      Pi.single (M := fun _ ↦ M) i (Λ.restriction (x i)) j := by
  simp [diagonal]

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
    · simp
    · simp [hij, hij.ne', hij.not_gt]
  right_inv x := by
    ext p
    · simp
    · simp [p.property, p.property.ne', p.property.not_gt]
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
    simp [← comap_ofPairing, hψ, h', hs]⟩

/-- If the transfer is surjective, then the pairings on a projective module which underlie a
hermitian form are the sums of a pairing and its transpose. -/
theorem exists_pairing_eq_iff_of_surjective [Module.Projective R P]
    (hΛ : Function.Surjective Λ.transfer) {φ : P →ₗ[R] J.FormDual P} :
    (∃ h : Λ.HermitianForm P, h.pairing = φ) ↔ ∃ ψ, ψ + J.formTranspose ψ = φ := by
  rw [(ofPairing_surjective hΛ).exists]
  simp

/-- The pairings on a projective module which underlie an even form are the sums of a
pairing and its transpose. -/
theorem exists_pairing_even_eq_iff {M : Type*} [AddCommGroup M] [Module R M]
    {J : ModuleWithInvolution R M} [Module.Projective R P] {φ : P →ₗ[R] J.FormDual P} :
    (∃ h : (even J).HermitianForm P, h.pairing = φ) ↔ ∃ ψ, ψ + J.formTranspose ψ = φ :=
  exists_pairing_eq_iff_of_surjective (even_transfer_surjective J)

/-! ### Forms on a direct sum -/

/-- The **orthogonal sum** `(v, w) ↦ h v + h' w` of two hermitian forms, a form on the direct sum
of the modules. -/
def prod (h : Λ.HermitianForm P) (h' : Λ.HermitianForm P') : Λ.HermitianForm (P × P') :=
  comap (LinearMap.fst R P P') h + comap (LinearMap.snd R P P') h'

@[simp]
theorem prod_apply (h : Λ.HermitianForm P) (h' : Λ.HermitianForm P') (v : P × P') :
    h.prod h' v = h v.1 + h' v.2 := by
  simp [prod]

@[simp]
theorem pairing_prod_apply (h : Λ.HermitianForm P) (h' : Λ.HermitianForm P') (v w : P × P') :
    (h.prod h').pairing v w = h.pairing v.1 w.1 + h'.pairing v.2 w.2 := by
  simp [prod]

/-- The change of form parameter of an orthogonal sum is the orthogonal sum of the changes. -/
@[simp]
protected theorem map_prod {Q' : Type*} [AddCommMonoid Q'] {Λ' : J.FormParameter Q'}
    (f : Λ.Hom Λ') (h : Λ.HermitianForm P) (h' : Λ.HermitianForm P') :
    map f (h.prod h') = (map f h).prod (map f h') := by
  ext <;> simp

/-- The pullback of an orthogonal sum along a product of linear maps is the orthogonal sum of the
pullbacks. -/
@[simp]
theorem comap_prodMap_prod {P₁ P₁' : Type*} [AddCommMonoid P₁] [Module R P₁] [AddCommMonoid P₁']
    [Module R P₁'] (u : P₁ →ₗ[R] P) (u' : P₁' →ₗ[R] P') (h : Λ.HermitianForm P)
    (h' : Λ.HermitianForm P') :
    comap (u.prodMap u') (h.prod h') = (comap u h).prod (comap u' h') := by
  ext <;> simp

/-- The negative of an orthogonal sum is the orthogonal sum of the negatives. -/
@[simp]
theorem neg_prod {Q : Type*} [AddCommGroup Q] {M : Type*} [AddCommGroup M] [Module R M]
    {J : ModuleWithInvolution R M} {Λ : J.FormParameter Q} (h : Λ.HermitianForm P)
    (h' : Λ.HermitianForm P') : -h.prod h' = (-h).prod (-h') := by
  ext <;> simp [add_comm]

/-- The orthogonal sum of two forms with bijective pairings has a bijective pairing. -/
theorem bijective_pairing_prod {h : Λ.HermitianForm P} {h' : Λ.HermitianForm P'}
    (hh : Function.Bijective h.pairing) (hh' : Function.Bijective h'.pairing) :
    Function.Bijective (h.prod h').pairing := by
  have heq : (h.prod h').pairing =
      (J.prodForm (.ofBijective _ hh) (.ofBijective _ hh')).toLinearMap := by
    ext <;> simp
  rw [heq]
  exact LinearEquiv.bijective _

/-- The hermitian forms on a direct sum: a form on each summand, and a pairing between them. -/
def prodEquiv :
    Λ.HermitianForm (P × P') ≃+
      Λ.HermitianForm P × Λ.HermitianForm P' × (P →ₗ[R] J.FormDual P') where
  toFun h := (comap (LinearMap.inl R P P') h, comap (LinearMap.inr R P P') h,
    J.formDualMap (LinearMap.inr R P P') ∘ₗ h.pairing ∘ₗ LinearMap.inl R P P')
  invFun x := x.fst.prod x.snd.fst +
    ofPairing Λ (J.formDualMap (LinearMap.snd R P P') ∘ₗ x.snd.snd ∘ₗ LinearMap.fst R P P')
  left_inv h := by
    have hid : LinearMap.inl R P P' ∘ₗ LinearMap.fst R P P' +
        LinearMap.inr R P P' ∘ₗ LinearMap.snd R P P' = LinearMap.id := by ext <;> simp
    have hadd := comap_add (LinearMap.inl R P P' ∘ₗ LinearMap.fst R P P')
      (LinearMap.inr R P P' ∘ₗ LinearMap.snd R P P') h
    rw [hid, comap_id, AddMonoidHom.id_apply] at hadd
    simpa [prod, LinearMap.comp_assoc] using hadd.symm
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
      x.fst.prod x.snd.fst +
        ofPairing Λ (J.formDualMap (LinearMap.snd R P P') ∘ₗ x.snd.snd ∘ₗ LinearMap.fst R P P') :=
  (rfl)

/-! ### Forms on a retract -/

/-- The hermitian forms on a retract `P` of `P'`, with inclusion `i` and projection `p`, are the
image of the pullback along the idempotent `i ∘ p` of `P'`. -/
def retractEquiv (i : P →ₗ[R] P') (p : P' →ₗ[R] P) (hpi : p ∘ₗ i = LinearMap.id) :
    Λ.HermitianForm P ≃+ AddMonoidHom.mrange (comap (Λ := Λ) (i ∘ₗ p)) :=
  have hip : Function.LeftInverse (comap (Λ := Λ) i) (comap p) := fun h ↦ by
    simp [hpi]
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
