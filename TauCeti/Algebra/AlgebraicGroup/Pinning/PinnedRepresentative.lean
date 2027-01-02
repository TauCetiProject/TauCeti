/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.OuterAutomorphism
public import TauCeti.Algebra.AlgebraicGroup.Pinning.OuterAutomorphism
import TauCeti.Algebra.AlgebraicGroup.Pinning.Conjugacy
import TauCeti.CategoryTheory.Aut.Basic

/-!
# Pinned representatives of isomorphisms and of outer actions

Let `G = Spec H` and `G' = Spec L` be reductive groups over an algebraically closed field `k` of
characteristic zero, with pinnings `P` and `Q`. The class of an isomorphism `G' ≅ G` up to inner
automorphisms contains exactly one isomorphism that matches the two pinnings, up to a reindexing of
the characters. This file defines this pinned representative and shows that it is compatible with
identities, inverses and composition.

For `G' = G` this gives a canonical isomorphism between two pinnings of the same group. It is the
inner automorphism of a point `x` that conjugates one pinning to the other, and it does not depend
on `x`, which is unique only up to central points.

An outer action on `G` is a homomorphism `μ` from a group `W` to the group of outer automorphisms.
It has exactly one lift to an action by pinned automorphisms of `P`. The pinned representatives of
isomorphisms are equivariant for these lifts. So the lifts for two pinnings of `G` are conjugate by
a point of `G`. This is why the L-group of a reductive group does not depend on a pinning of the
dual group.

The statements here are about outer actions and not about actions on a based root datum. Two lifts
of one action on a based root datum, for two pinnings of `G`, have the same outer action if the
identifications of the root data differ by an inner automorphism, or by an outer automorphism that
commutes with the action. Otherwise they can have different outer actions.

## Main definitions

* `TauCeti.Pinning.pinnedIso`: the pinned representative of an isomorphism.
* `TauCeti.Pinning.pinnedLift`: the action by pinned automorphisms that lifts an outer action.

## Main results

* `TauCeti.Pinning.existsUnique_comapOfIso_eq_reindex`: existence and uniqueness of the pinned
  representative.
* `TauCeti.Pinning.pinnedIso_refl`, `TauCeti.Pinning.pinnedIso_symm` and
  `TauCeti.Pinning.pinnedIso_trans`: compatibility with the groupoid structure.
* `TauCeti.Pinning.pinnedIso_eq_pinnedIso_iff`: two isomorphisms have the same pinned
  representative exactly when they differ by an inner automorphism.
* `TauCeti.Pinning.pinnedIso_asIso`: for an automorphism the pinned representative is given by
  `TauCeti.Pinning.outerAutEquivPinnedAut`.
* `TauCeti.Pinning.conjAut_eq_of_comapOfIso_eq_reindex`: over a domain of characteristic zero,
  isomorphisms which match two pinnings are equivariant for pinned automorphisms with corresponding
  outer classes.
* `TauCeti.Pinning.conjAut_pinnedIso`: pinned representatives are equivariant for pinned
  automorphisms with corresponding outer classes.
* `TauCeti.Pinning.pinnedLift_apply_eq_iff`: the characterization of the lift of an outer action.
* `TauCeti.Pinning.exists_forall_eq_innerAut_mul`: two actions by pinned automorphisms, for two
  pinnings of a group, are conjugate by a point if they have the same outer action.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Proposition 7.1.6 and Theorem 7.1.9.
* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations
  and Galois representations*, arXiv:1009.0785v3, §2.1.
-/

public section

noncomputable section

open CategoryTheory

open CommHopfAlgCat (innerAut_asIso innerConjugationIso_inv_point innerConjugationIso_mul
  innerConjugationIso_one)

open TauCeti.CommHopfAlgCat (outerAutCongr outerAutCongr_mk trans_innerConjugationIso)

namespace TauCeti.Pinning

universe u

/-! ### Equivariance of isomorphisms which match pinnings -/

section Domain

variable {R : Type u} [CommRing R] [IsDomain R] [CharZero R] {H L : CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] [Algebra.Smooth R H] [Algebra.FiniteType R L] [Algebra.Smooth R L]
  {r : ℕ} {P : Pinning R H r}

/-- **Isomorphisms which match pinnings are equivariant.** Over a domain of characteristic zero, let
`f` match two pinnings, up to reindexing, and let `σ` and `τ` be pinned automorphisms whose outer
classes correspond under `f`. Then conjugation by `f` carries `σ` to `τ`. -/
theorem conjAut_eq_of_comapOfIso_eq_reindex {Q : Pinning R L r} {f : H ≅ L}
    (hf : ∃ φ, Q.comapOfIso f = P.reindex φ) {σ : Aut H} {τ : Aut L} (hσ : σ ∈ P.pinnedAut)
    (hτ : τ ∈ Q.pinnedAut) (h : outerAutCongr f (QuotientGroup.mk σ) = QuotientGroup.mk τ) :
    f.conjAut σ = τ := by
  rw [outerAutCongr_mk, QuotientGroup.eq] at h
  exact inv_mul_eq_one.mp (Subgroup.disjoint_def.mp Q.disjoint_range_innerAut_pinnedAut h
    (mul_mem (inv_mem (conjAut_mem_pinnedAut hf hσ)) hτ))

/-- **Pinned automorphisms for two pinnings in one outer class are conjugate.** Over a domain of
characteristic zero, let `σ` and `σ'` be pinned automorphisms for two pinnings of `G` that agree
modulo inner automorphisms. Then `σ' = Int(x) ∘ σ ∘ Int(x)⁻¹` for every point `x` that conjugates
the first pinning to the second. -/
theorem eq_innerAut_mul {P' : Pinning R H r} {x : WithConv (H →ₐ[R] R)}
    (hx : ∃ φ, P'.comapOfIso (H.innerAut x).asIso = P.reindex φ) {σ σ' : Aut H}
    (hσ : σ ∈ P.pinnedAut) (hσ' : σ' ∈ P'.pinnedAut)
    (h : (QuotientGroup.mk σ : Aut H ⧸ H.innerAut.range) = QuotientGroup.mk σ') :
    σ' = H.innerAut x * σ * (H.innerAut x)⁻¹ := by
  rw [← Aut.asIso_conjAut, conjAut_eq_of_comapOfIso_eq_reindex hx hσ hσ']
  rw [innerAut_asIso, CommHopfAlgCat.outerAutCongr_innerConjugationIso, MulEquiv.refl_apply, h]

end Domain

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H L K : CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] [Algebra.FiniteType k L] [Algebra.Smooth k L]
  [Algebra.FiniteType k K] [Algebra.Smooth k K] {r : ℕ} (P : Pinning k H r) (Q : Pinning k L r)
  (S : Pinning k K r)

/-! ### The pinned representative of an isomorphism -/

/-- **Existence and uniqueness of the pinned representative.** The class of an isomorphism of
reductive groups up to inner automorphisms contains exactly one isomorphism which matches given
pinnings, up to reindexing. -/
theorem existsUnique_comapOfIso_eq_reindex (e : H ≅ L) :
    ∃! f : H ≅ L, (∃ φ, Q.comapOfIso f = P.reindex φ) ∧ ∃ g, f = H.innerConjugationIso g ≪≫ e := by
  obtain ⟨g, φ, h⟩ := exists_comapOfIso_innerConjugationIso_eq_reindex (Q.comapOfIso e) P
  rw [comapOfIso_comapOfIso] at h
  refine ⟨_, ⟨⟨φ, h⟩, g, rfl⟩, ?_⟩
  rintro _ ⟨⟨ψ, h'⟩, g', rfl⟩
  have hg : H.innerConjugationIso g' ≪≫ e =
      H.innerConjugationIso (g' * g⁻¹) ≪≫ H.innerConjugationIso g ≪≫ e := by
    rw [← Iso.trans_assoc, ← innerConjugationIso_mul, inv_mul_cancel_right]
  rw [hg, comapOfIso_innerConjugationIso_trans_eq_reindex_iff h,
    ← CommHopfAlgCat.innerConjugationIso_eq_refl_iff] at h'
  rw [hg, h'.1, Iso.refl_trans]

/-- **The pinned representative of an isomorphism** `e : H ≅ L` of coordinate rings. It is the
unique isomorphism that differs from `e` by an inner automorphism and transports the pinning `Q` to
a reindexing of `P`, see `TauCeti.Pinning.pinnedIso_eq_iff`. -/
def pinnedIso (e : H ≅ L) : H ≅ L :=
  (P.existsUnique_comapOfIso_eq_reindex Q e).choose

/-- The pinned representative matches the pinnings. -/
theorem exists_comapOfIso_pinnedIso (e : H ≅ L) :
    ∃ φ, Q.comapOfIso (P.pinnedIso Q e) = P.reindex φ :=
  (P.existsUnique_comapOfIso_eq_reindex Q e).choose_spec.1.1

/-- The pinned representative of `e` differs from `e` by an inner automorphism. -/
theorem exists_pinnedIso_eq (e : H ≅ L) :
    ∃ g, P.pinnedIso Q e = H.innerConjugationIso g ≪≫ e :=
  (P.existsUnique_comapOfIso_eq_reindex Q e).choose_spec.1.2

/-- An isomorphism and its pinned representative transport outer automorphisms in the same way. -/
@[simp]
theorem outerAutCongr_pinnedIso (e : H ≅ L) :
    outerAutCongr (P.pinnedIso Q e) = outerAutCongr e := by
  obtain ⟨g, hg⟩ := P.exists_pinnedIso_eq Q e
  rw [hg, CommHopfAlgCat.outerAutCongr_innerConjugationIso_trans]

variable {P Q} in
/-- The characterization of the pinned representative. -/
theorem pinnedIso_eq_iff {e f : H ≅ L} :
    P.pinnedIso Q e = f ↔
      (∃ φ, Q.comapOfIso f = P.reindex φ) ∧ ∃ g, f = H.innerConjugationIso g ≪≫ e := by
  refine ⟨?_, fun h ↦ ((P.existsUnique_comapOfIso_eq_reindex Q e).choose_spec.2 f h).symm⟩
  rintro rfl
  exact ⟨P.exists_comapOfIso_pinnedIso Q e, P.exists_pinnedIso_eq Q e⟩

variable {P Q} in
/-- An isomorphism is its own pinned representative exactly when it matches the pinnings. -/
theorem pinnedIso_eq_self_iff {e : H ≅ L} :
    P.pinnedIso Q e = e ↔ ∃ φ, Q.comapOfIso e = P.reindex φ := by
  rw [pinnedIso_eq_iff, and_iff_left ⟨1, by rw [innerConjugationIso_one, Iso.refl_trans]⟩]

/-- A pinned representative is its own pinned representative. -/
@[simp]
theorem pinnedIso_pinnedIso (e : H ≅ L) : P.pinnedIso Q (P.pinnedIso Q e) = P.pinnedIso Q e :=
  pinnedIso_eq_self_iff.mpr (P.exists_comapOfIso_pinnedIso Q e)

/-- **The pinned representative depends only on the class up to inner automorphisms** of the source
of the coordinate map. -/
@[simp]
theorem pinnedIso_innerConjugationIso_trans (g : WithConv (H →ₐ[k] k)) (e : H ≅ L) :
    P.pinnedIso Q (H.innerConjugationIso g ≪≫ e) = P.pinnedIso Q e := by
  obtain ⟨x, hx⟩ := P.exists_pinnedIso_eq Q e
  refine pinnedIso_eq_iff.mpr ⟨P.exists_comapOfIso_pinnedIso Q e, x * g⁻¹, ?_⟩
  rw [hx, ← Iso.trans_assoc, ← innerConjugationIso_mul, inv_mul_cancel_right]

/-- The pinned representative depends only on the class up to inner automorphisms of the target of
the coordinate map. -/
@[simp]
theorem pinnedIso_trans_innerConjugationIso (e : H ≅ L) (g : WithConv (L →ₐ[k] k)) :
    P.pinnedIso Q (e ≪≫ L.innerConjugationIso g) = P.pinnedIso Q e := by
  rw [trans_innerConjugationIso, pinnedIso_innerConjugationIso_trans]

@[simp]
theorem pinnedIso_innerConjugationIso_symm_trans (g : WithConv (H →ₐ[k] k)) (e : H ≅ L) :
    P.pinnedIso Q ((H.innerConjugationIso g).symm ≪≫ e) = P.pinnedIso Q e := by
  rw [← innerConjugationIso_inv_point, pinnedIso_innerConjugationIso_trans]

@[simp]
theorem pinnedIso_trans_innerConjugationIso_symm (e : H ≅ L) (g : WithConv (L →ₐ[k] k)) :
    P.pinnedIso Q (e ≪≫ (L.innerConjugationIso g).symm) = P.pinnedIso Q e := by
  rw [← innerConjugationIso_inv_point, pinnedIso_trans_innerConjugationIso]

/-- For two pinnings of one group, all inner automorphisms have the same pinned representative. -/
@[simp]
theorem pinnedIso_innerConjugationIso (P' : Pinning k H r) (g : WithConv (H →ₐ[k] k)) :
    P.pinnedIso P' (H.innerConjugationIso g) = P.pinnedIso P' (Iso.refl H) := by
  rw [← P.pinnedIso_innerConjugationIso_trans P' g (Iso.refl H), Iso.trans_refl]

@[simp]
theorem pinnedIso_innerConjugationIso_symm (P' : Pinning k H r) (g : WithConv (H →ₐ[k] k)) :
    P.pinnedIso P' (H.innerConjugationIso g).symm = P.pinnedIso P' (Iso.refl H) := by
  rw [← innerConjugationIso_inv_point, pinnedIso_innerConjugationIso]

variable {P Q} in
/-- **Two isomorphisms have the same pinned representative exactly when they differ by an inner
automorphism.** -/
theorem pinnedIso_eq_pinnedIso_iff {e f : H ≅ L} :
    P.pinnedIso Q e = P.pinnedIso Q f ↔ ∃ g, f = H.innerConjugationIso g ≪≫ e := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ ↦ by rw [hg, pinnedIso_innerConjugationIso_trans]⟩
  obtain ⟨x, hx⟩ := P.exists_pinnedIso_eq Q e
  obtain ⟨y, hy⟩ := P.exists_pinnedIso_eq Q f
  refine ⟨y⁻¹ * x, ?_⟩
  rw [innerConjugationIso_mul, Iso.trans_assoc, ← hx, h, hy, innerConjugationIso_inv_point,
    Iso.symm_self_id_assoc]

/-- **The pinned representative of an automorphism** is the pinned automorphism in its class modulo
inner automorphisms. -/
theorem pinnedIso_asIso (σ : Aut H) :
    P.pinnedIso P σ.asIso = (P.outerAutEquivPinnedAut (QuotientGroup.mk σ) : Aut H).asIso := by
  obtain ⟨g, hg⟩ := H.range_centerQuotientAut_eq.le
    (P.outerAutEquivPinnedAut_mk_eq_iff.mp (Eq.refl (P.outerAutEquivPinnedAut σ)))
  refine pinnedIso_eq_iff.mpr
    ⟨P.mem_pinnedAut_iff.mp (P.outerAutEquivPinnedAut σ).property, g⁻¹, ?_⟩
  rw [← innerAut_asIso, ← Aut.mul_asIso, hg, mul_inv_cancel_left]

/-- The pinned representative of the identity, for one pinning, is the identity. -/
@[simp]
theorem pinnedIso_refl : P.pinnedIso P (Iso.refl H) = Iso.refl H :=
  pinnedIso_eq_self_iff.mpr ⟨.refl _, by rw [comapOfIso_refl, reindex_refl]⟩

/-- **Pinned representatives compose.** -/
@[simp]
theorem pinnedIso_trans (e : H ≅ L) (f : L ≅ K) :
    P.pinnedIso Q e ≪≫ Q.pinnedIso S f = P.pinnedIso S (e ≪≫ f) := by
  obtain ⟨φ, hφ⟩ := P.exists_comapOfIso_pinnedIso Q e
  obtain ⟨ψ, hψ⟩ := Q.exists_comapOfIso_pinnedIso S f
  obtain ⟨g, hg⟩ := P.exists_pinnedIso_eq Q e
  obtain ⟨g', hg'⟩ := Q.exists_pinnedIso_eq S f
  refine (pinnedIso_eq_iff.mpr ⟨⟨_, comapOfIso_trans_eq_reindex hψ hφ⟩,
    g * BialgHom.mapDomain e.hom.hom g', ?_⟩).symm
  have h := congrArg (· ≪≫ f) (trans_innerConjugationIso e g')
  simp only [Iso.trans_assoc] at h
  rw [hg, hg', innerConjugationIso_mul]
  simp only [Iso.trans_assoc, h]

/-- The inverse of a pinned representative is the pinned representative of the inverse. -/
@[simp]
theorem pinnedIso_symm (e : H ≅ L) : (P.pinnedIso Q e).symm = Q.pinnedIso P e.symm := by
  ext1
  refine ((Iso.comp_hom_eq_id _).mp ?_).symm
  simp [← Iso.trans_hom]

variable {P} in
/-- **Two pinnings of one group.** The pinned representative of the identity is the inner
automorphism of `x` exactly when this inner automorphism carries one pinning to the other. By
`TauCeti.Pinning.exists_comapOfIso_innerAut_eq_reindex_iff_isCentralPoint` the point `x` is
unique up to central points. -/
theorem pinnedIso_refl_eq_innerAut_iff {P' : Pinning k H r} {x : WithConv (H →ₐ[k] k)} :
    P.pinnedIso P' (Iso.refl H) = (H.innerAut x).asIso ↔
      ∃ φ, P'.comapOfIso (H.innerAut x).asIso = P.reindex φ := by
  rw [pinnedIso_eq_iff, and_iff_left ⟨x⁻¹, by rw [innerAut_asIso, Iso.trans_refl]⟩]

/-! ### Equivariance of pinned representatives -/

section Equivariance

variable {P Q} {e : H ≅ L} {σ : Aut H} {τ : Aut L}

/-- **Pinned representatives are equivariant.** Let `σ` and `τ` be pinned automorphisms whose outer
classes correspond under `e`. Then conjugation by the pinned representative of `e` carries `σ` to
`τ`. -/
theorem conjAut_pinnedIso (hσ : σ ∈ P.pinnedAut) (hτ : τ ∈ Q.pinnedAut)
    (h : outerAutCongr e (QuotientGroup.mk σ) = QuotientGroup.mk τ) :
    (P.pinnedIso Q e).conjAut σ = τ :=
  conjAut_eq_of_comapOfIso_eq_reindex (P.exists_comapOfIso_pinnedIso Q e) hσ hτ
    (by rw [outerAutCongr_pinnedIso, h])

/-- Pinned representatives are equivariant, as an equation between homomorphisms of coordinate
rings. -/
@[reassoc]
theorem hom_comp_pinnedIso_hom (hσ : σ ∈ P.pinnedAut) (hτ : τ ∈ Q.pinnedAut)
    (h : outerAutCongr e (QuotientGroup.mk σ) = QuotientGroup.mk τ) :
    σ.asIso.hom ≫ (P.pinnedIso Q e).hom = (P.pinnedIso Q e).hom ≫ τ.asIso.hom := by
  rw [← conjAut_pinnedIso hσ hτ h, Iso.conjAut_apply]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]

end Equivariance

/-- **Actions by pinned automorphisms with the same outer action are conjugate by a point.** The
actions may belong to different pinnings of the group. One point works for all `w`. -/
theorem exists_forall_eq_innerAut_mul {P' : Pinning k H r} {W : Type*} {σ σ' : W → Aut H}
    (hσ : ∀ w, σ w ∈ P.pinnedAut) (hσ' : ∀ w, σ' w ∈ P'.pinnedAut)
    (h : ∀ w, (QuotientGroup.mk (σ w) : Aut H ⧸ H.innerAut.range) = QuotientGroup.mk (σ' w)) :
    ∃ x, ∀ w, σ' w = H.innerAut x * σ w * (H.innerAut x)⁻¹ :=
  let ⟨x, hx⟩ := P.exists_comapOfIso_innerAut_eq_reindex P'
  ⟨x, fun w ↦ eq_innerAut_mul hx (hσ w) (hσ' w) (h w)⟩

/-! ### The pinned lift of an outer action -/

section Lift

variable {W : Type*} [Monoid W] (μ : W →* Aut H ⧸ H.innerAut.range)

/-- **The pinned lift of an outer action** `μ` of `W` on a pinned group: the action by pinned
automorphisms whose classes modulo inner automorphisms are given by `μ`. Over an algebraically
closed field these are also the classes modulo the rational points of the adjoint group, with which
`TauCeti.Pinning.outerAutEquivPinnedAut` is stated. -/
def pinnedLift : W →* Aut H :=
  P.pinnedAut.subtype.comp (P.outerAutEquivPinnedAut.toMonoidHom.comp
    ((QuotientGroup.quotientMulEquivOfEq H.range_centerQuotientAut_eq.symm).toMonoidHom.comp μ))

/-- The value of the pinned lift in terms of the isomorphism between outer and pinned
automorphisms. -/
theorem pinnedLift_apply (w : W) :
    P.pinnedLift μ w = (P.outerAutEquivPinnedAut
      (QuotientGroup.quotientMulEquivOfEq H.range_centerQuotientAut_eq.symm (μ w)) : Aut H) :=
  (rfl)

/-- The pinned lift acts by pinned automorphisms. -/
theorem pinnedLift_mem_pinnedAut (w : W) : P.pinnedLift μ w ∈ P.pinnedAut := by
  rw [pinnedLift_apply]
  exact (P.outerAutEquivPinnedAut _).property

/-- The outer class of the pinned lift is the given one. -/
@[simp]
theorem mk_pinnedLift (w : W) :
    (QuotientGroup.mk (P.pinnedLift μ w) : Aut H ⧸ H.innerAut.range) = μ w := by
  apply (QuotientGroup.quotientMulEquivOfEq H.range_centerQuotientAut_eq.symm).injective
  rw [QuotientGroup.quotientMulEquivOfEq_mk, pinnedLift_apply, mk_outerAutEquivPinnedAut]

variable {P μ} in
/-- The value of the pinned lift at `w` is the unique pinned automorphism in the class `μ w`. -/
theorem pinnedLift_apply_eq_iff {w : W} {σ : Aut H} :
    P.pinnedLift μ w = σ ↔ σ ∈ P.pinnedAut ∧ QuotientGroup.mk σ = μ w := by
  refine ⟨?_, fun ⟨hσ, h⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨P.pinnedLift_mem_pinnedAut μ w, P.mk_pinnedLift μ w⟩
  · rw [pinnedLift_apply, ← h, QuotientGroup.quotientMulEquivOfEq_mk,
      P.outerAutEquivPinnedAut_mk_coe ⟨σ, hσ⟩]

/-- **An action by pinned automorphisms is the pinned lift of its outer action.** -/
theorem pinnedLift_mk'_comp {σ : W →* Aut H} (hσ : ∀ w, σ w ∈ P.pinnedAut) :
    P.pinnedLift ((QuotientGroup.mk' _).comp σ) = σ :=
  MonoidHom.ext fun w ↦ pinnedLift_apply_eq_iff.mpr ⟨hσ w, by simp⟩

/-- The trivial outer action, for example that of an inner form of a split group, lifts to the
trivial action. -/
@[simp]
theorem pinnedLift_one : P.pinnedLift (1 : W →* Aut H ⧸ H.innerAut.range) = 1 :=
  MonoidHom.ext fun _ ↦ pinnedLift_apply_eq_iff.mpr ⟨one_mem _, by simp⟩

/-- The pinned lift restricts along homomorphisms, for example from the Galois group to the Weil
group. -/
@[simp]
theorem pinnedLift_comp {W' : Type*} [Monoid W'] (f : W' →* W) :
    P.pinnedLift (μ.comp f) = (P.pinnedLift μ).comp f :=
  MonoidHom.ext fun _ ↦ pinnedLift_apply_eq_iff.mpr ⟨P.pinnedLift_mem_pinnedAut μ _, by simp⟩

/-- The pinned lift has the same kernel as the outer action. So it has open kernel or finite image
if the outer action has. -/
@[simp]
theorem ker_pinnedLift {W : Type*} [Group W] (μ : W →* Aut H ⧸ H.innerAut.range) :
    (P.pinnedLift μ).ker = μ.ker := by
  ext w
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, pinnedLift_apply_eq_iff, and_iff_right (one_mem _),
    QuotientGroup.mk_one, eq_comm]

/-- **The pinned lifts for two pinnings are conjugate**, by every point which conjugates one pinning
to the other. -/
theorem pinnedLift_eq_innerAut_mul {P' : Pinning k H r} {x : WithConv (H →ₐ[k] k)}
    (hx : ∃ φ, P'.comapOfIso (H.innerAut x).asIso = P.reindex φ) (w : W) :
    P'.pinnedLift μ w = H.innerAut x * P.pinnedLift μ w * (H.innerAut x)⁻¹ :=
  eq_innerAut_mul hx (P.pinnedLift_mem_pinnedAut μ w) (P'.pinnedLift_mem_pinnedAut μ w)
    (by rw [mk_pinnedLift, mk_pinnedLift])

/-- **Pinned representatives carry the pinned lift of an outer action to the pinned lift of the
transported outer action.** -/
@[simp]
theorem conjAut_pinnedIso_pinnedLift (e : H ≅ L) (w : W) :
    (P.pinnedIso Q e).conjAut (P.pinnedLift μ w) =
      Q.pinnedLift ((outerAutCongr e).toMonoidHom.comp μ) w :=
  conjAut_pinnedIso (P.pinnedLift_mem_pinnedAut μ w) (Q.pinnedLift_mem_pinnedAut _ w) (by simp)

end Lift

end TauCeti.Pinning
