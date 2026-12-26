/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Hom.TwistedNorm.Cyclic.TwistedConj
public import TauCeti.GroupTheory.FixedSubgroup.InnerTwist
import TauCeti.Data.Fin.PartialProd

/-!
# Shapiro's lemma for twisted conjugacy

Let `F` be an endomorphism of a group `G`, let `τ` be an endomorphism of a group `Q`, and let
`e : G → Q` be a homomorphism with `e (F ^ m g) = τ (e g)`. The *twisted norm*
`b ↦ e (b * F b * ⋯ * F ^ (m - 1) b)` carries `F`-twisted conjugation by `g` to `τ`-twisted
conjugation by `e g`, so it induces a map from the `F`-twisted conjugacy classes of `G` to the
`τ`-twisted conjugacy classes of `Q`.

Suppose that `m ≠ 0` and that `g ↦ (e g, e (F g), …, e (F ^ (m - 1) g))` is a bijection from `G` to
`Q ^ m`. In other words, `G` with `F` is coinduced from `Q` with `τ`, along the inclusion of the
`m`-th powers in the powers of one element. Then the norm is a bijection on twisted conjugacy
classes, and `e` maps the fixed points of the inner twist of `F` by `b` isomorphically onto the
fixed points of the inner twist of `τ` by the norm of `b`. For `F` and `τ` bijective, these are
statements about the nonabelian cohomology of the infinite cyclic group with coefficients in `G` and
`Q`, and together they are Shapiro's lemma for the subgroup of index `m`.

For `τ = 1`, that is, for `F ^ m = 1`, the fixed points in `Q` are the centralizer of the norm of
`b`.

The bijection with `Q ^ m` turns `F` into the cyclic shift `(x₀, …, x_{m-1}) ↦ (x₁, …, τ x₀)`, so
the proofs are the case of the family `1, …, 1, τ` of the statements on cyclic products in
`TauCeti.Algebra.Group.Hom.TwistedNorm.Cyclic.TwistedConj`.

## Main definitions

* `MonoidHom.TwistedConjClasses.norm`: the map on twisted conjugacy classes induced by the twisted
  norm.
* `MonoidHom.TwistedConjClasses.normEquiv`: in the coinduced case, it is a bijection.
* `MonoidHom.fixedSubgroupConjCompEquiv`: in the coinduced case, the isomorphism from the fixed
  points of the inner twist of `F` by `b` to those of the inner twist of `τ` by the norm of `b`.
* `MonoidHom.fixedSubgroupConjCompEquivCentralizer`: for `F ^ m = 1`, the isomorphism from the fixed
  points of the inner twist by `b` to the centralizer of the norm of `b`.

## Main results

* `MonoidHom.existsUnique_apply_eq_and_mul_mul_inv_eq`: in the coinduced case, each element which
  conjugates the norm of `b` to the norm of `c` is the image of exactly one element which conjugates
  `b` to `c`.
* `MonoidHom.TwistedConjClasses.map_norm`: the norm on classes is natural.

## References

* R. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §1.10.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*,
  Ann. of Math. 185 (2017), Remark 3.6 and Lemma 3.7.
-/

public section

open TauCeti

namespace MonoidHom

variable {G Q : Type*} [Group G] [Group Q] {F : G →* G} {τ : Q →* Q} {m : ℕ} {e : G →* Q}

/-- **The norm of a twisted conjugate.** If `e` intertwines `F ^ m` with `τ`, the image under `e` of
the twisted norm of length `m` carries `F`-twisted conjugation by `g` to `τ`-twisted conjugation by
`e g`. -/
theorem apply_twistedNorm_mul_mul_inv (hF : ∀ g, e ((⇑F)^[m] g) = τ (e g)) (g b : G) :
    e (F.twistedNorm m (g * b * (F g)⁻¹)) = e g * e (F.twistedNorm m b) * (τ (e g))⁻¹ := by
  rw [twistedNorm_mul_mul_inv_apply, map_mul, map_mul, map_inv, hF]

namespace TwistedConjClasses

/-- **The norm on twisted conjugacy classes.** For a homomorphism `e : G → Q` which intertwines
`F ^ m` with `τ`, the map from the `F`-twisted conjugacy classes of `G` to the `τ`-twisted conjugacy
classes of `Q` which sends the class of `b` to the class of `e (b * F b * ⋯ * F ^ (m - 1) b)`. -/
def norm (hF : ∀ g, e ((⇑F)^[m] g) = τ (e g)) : F.TwistedConjClasses → τ.TwistedConjClasses :=
  lift (fun b ↦ mk τ (e (F.twistedNorm m b))) fun g b ↦ by
    rw [apply_twistedNorm_mul_mul_inv hF, mk_mul_mul_inv]

/-- The norm sends the class of `b` to the class of `e (b * F b * ⋯ * F ^ (m - 1) b)`. -/
@[simp]
theorem norm_mk (hF : ∀ g, e ((⇑F)^[m] g) = τ (e g)) (b : G) :
    norm hF (mk F b) = mk τ (e (F.twistedNorm m b)) :=
  lift_mk _ _ b

/-- **Naturality of the norm.** The norms for `e : G → Q` and `e' : G' → Q'` commute with the maps
induced by homomorphisms `κ : G → G'` and `μ : Q → Q'` with `μ ∘ e = e' ∘ κ`. -/
theorem map_norm {G' Q' : Type*} [Group G'] [Group Q'] {F' : G' →* G'} {τ' : Q' →* Q'}
    {e' : G' →* Q'} (hF : ∀ g, e ((⇑F)^[m] g) = τ (e g)) (hF' : ∀ g, e' ((⇑F')^[m] g) = τ' (e' g))
    {κ : G →* G'} {μ : Q →* Q'} (hκ : κ.comp F = F'.comp κ) (hμ : μ.comp τ = τ'.comp μ)
    (h : ∀ g, μ (e g) = e' (κ g)) (c : F.TwistedConjClasses) :
    map μ hμ (norm hF c) = norm hF' (map κ hκ c) := by
  obtain ⟨b, rfl⟩ := mk_surjective F c
  rw [norm_mk, map_mk, map_mk, norm_mk, h, map_twistedNorm κ (fun x ↦ DFunLike.congr_fun hκ x)]

end TwistedConjClasses

section Coinduced

/-- The family of endomorphisms `1, …, 1, τ`. -/
private def lastFamily (n : ℕ) (τ : Monoid.End Q) : Fin (n + 1) → Monoid.End Q :=
  Fin.snoc (fun _ ↦ 1) τ

private theorem lastFamily_castSucc {n : ℕ} {τ : Monoid.End Q} (i : Fin n) :
    lastFamily n τ i.castSucc = 1 :=
  Fin.snoc_castSucc (α := fun _ ↦ Monoid.End Q) _ _ i

private theorem lastFamily_last {n : ℕ} {τ : Monoid.End Q} : lastFamily n τ (Fin.last n) = τ :=
  Fin.snoc_last (α := fun _ ↦ Monoid.End Q) _ _

private theorem partialProd_lastFamily_castSucc {n : ℕ} {τ : Monoid.End Q} (i : Fin (n + 1)) :
    Fin.partialProd (lastFamily n τ) i.castSucc = 1 := by
  induction i using Fin.induction with
  | zero => exact Fin.partialProd_zero _
  | succ i ih =>
    rw [← Fin.succ_castSucc, Fin.partialProd_succ, ih, lastFamily_castSucc, one_mul]

private theorem partialProd_lastFamily_last {n : ℕ} {τ : Monoid.End Q} :
    Fin.partialProd (lastFamily n τ) (Fin.last (n + 1)) = τ := by
  rw [← Fin.succ_last, Fin.partialProd_succ, partialProd_lastFamily_castSucc, lastFamily_last,
    one_mul]

/-- The coordinates `e g, e (F g), …, e (F ^ n g)` turn `F` into the cyclic shift. -/
private theorem cyclicShift_lastFamily {n : ℕ} {τ : Monoid.End Q}
    (hF : ∀ g, e ((⇑F)^[n + 1] g) = τ (e g)) (g : G) :
    cyclicShift (lastFamily n τ) (fun i ↦ e ((⇑F)^[i] g)) =
      fun i : Fin (n + 1) ↦ e ((⇑F)^[i] (F g)) := by
  funext i
  rw [cyclicShift_apply, finRotate_apply, ← Function.iterate_succ_apply]
  cases i using Fin.lastCases with
  | last =>
    rw [lastFamily_last, Fin.last_add_one, Fin.val_zero, Function.iterate_zero_apply, Fin.val_last,
      Nat.succ_eq_add_one, hF]
  | cast i =>
    rw [lastFamily_castSucc, Fin.coeSucc_eq_succ, Fin.val_succ, Monoid.End.coe_one, id_eq,
      Fin.val_castSucc]

private theorem familyTwistedProd_lastFamily {n : ℕ} (τ : Monoid.End Q) (b : G) :
    familyTwistedProd (lastFamily n τ) (fun i ↦ e ((⇑F)^[i] b)) =
      e (F.twistedNorm (n + 1) b) := by
  have h (i : Fin (n + 1)) (x : Q) : Fin.partialProd (lastFamily n τ) i.castSucc x = x := by
    rw [partialProd_lastFamily_castSucc, Monoid.End.coe_one, id_eq]
  simp only [familyTwistedProd_def, h, twistedNorm_eq_list_prod_iterate, map_list_prod,
    List.map_map, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, Function.comp_def]

/-- **Transporters in a coinduced group.** Let `e` intertwine `F ^ m` with `τ`, for `m ≠ 0`, and let
`g ↦ (e g, e (F g), …, e (F ^ (m - 1) g))` be a bijection from `G` to `Q ^ m`. If `h` conjugates the
norm of `b` to the norm of `c`, for conjugation twisted by `τ`, then there is exactly one `g` with
`e g = h` which conjugates `b` to `c`, for conjugation twisted by `F`. -/
theorem existsUnique_apply_eq_and_mul_mul_inv_eq (hm : m ≠ 0)
    (hF : ∀ g, e ((⇑F)^[m] g) = τ (e g))
    (he : Function.Bijective fun (g : G) (i : Fin m) ↦ e ((⇑F)^[i] g)) {b c : G} {h : Q}
    (hh : h * e (F.twistedNorm m b) * (τ h)⁻¹ = e (F.twistedNorm m c)) :
    ∃! g, e g = h ∧ g * b * (F g)⁻¹ = c := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [← familyTwistedProd_lastFamily τ, ← familyTwistedProd_lastFamily τ] at hh
  -- In the coordinates given by `he` this is the statement on the cyclic shift.
  refine (he.existsUnique_iff.trans (existsUnique_congr fun g ↦ and_congr ?_ ?_)).mp
    (existsUnique_mul_mul_cyclicShift_inv_eq partialProd_lastFamily_last hh)
  · simp
  · rw [cyclicShift_lastFamily hF, ← he.injective.eq_iff]
    simp only [funext_iff, Pi.mul_apply, Pi.inv_apply, iterate_map_mul, iterate_map_inv, map_mul,
      map_inv]

variable (hm : m ≠ 0) (hF : ∀ g, e ((⇑F)^[m] g) = τ (e g))
  (he : Function.Bijective fun (g : G) (i : Fin m) ↦ e ((⇑F)^[i] g))

namespace TwistedConjClasses

include hm he in
/-- **Shapiro's lemma for twisted conjugacy classes**: in the coinduced case the norm is a bijection
from the `F`-twisted conjugacy classes of `G` to the `τ`-twisted conjugacy classes of `Q`. -/
theorem norm_bijective : Function.Bijective (norm hF) := by
  refine ⟨fun c c' h ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := mk_surjective F c
    obtain ⟨b, rfl⟩ := mk_surjective F c'
    rw [norm_mk, norm_mk, mk_eq_mk_iff] at h
    obtain ⟨h, hh⟩ := h
    obtain ⟨g, ⟨-, hg⟩, -⟩ := existsUnique_apply_eq_and_mul_mul_inv_eq hm hF he hh
    exact mk_eq_mk_iff.mpr ⟨g, hg⟩
  · obtain ⟨a, rfl⟩ := mk_surjective τ c
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    obtain ⟨b, hb⟩ := he.surjective (Pi.mulSingle 0 a)
    refine ⟨mk F b, ?_⟩
    rw [norm_mk, ← familyTwistedProd_lastFamily τ]
    exact congrArg (mk τ) ((congrArg _ hb).trans (familyTwistedProd_mulSingle_zero _ a))

/-- **Shapiro's lemma for twisted conjugacy classes**, as an equivalence: in the coinduced case, the
bijection from the `F`-twisted conjugacy classes of `G` to the `τ`-twisted conjugacy classes of `Q`
which is given by the norm. -/
noncomputable def normEquiv : F.TwistedConjClasses ≃ τ.TwistedConjClasses :=
  Equiv.ofBijective (norm hF) (norm_bijective hm hF he)

@[simp]
theorem normEquiv_apply (c : F.TwistedConjClasses) : normEquiv hm hF he c = norm hF c :=
  (rfl)

/-- The inverse of the bijection sends the class of `a` to the class of any `b` with coordinates
`e b = a` and `e (F ^ i b) = 1` for `0 < i < m`. -/
theorem normEquiv_symm_mk {a : Q} {b : G} (hb : e b = a)
    (hb' : ∀ i, 0 < i → i < m → e ((⇑F)^[i] b) = 1) :
    (normEquiv hm hF he).symm (mk τ a) = mk F b := by
  rw [Equiv.symm_apply_eq, normEquiv_apply, norm_mk, twistedNorm_eq_list_prod_iterate]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map, map_mul,
    Function.iterate_zero_apply, hb, map_list_prod, List.prod_eq_one, mul_one]
  simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply]
  rintro _ ⟨i, hi, rfl⟩
  exact hb' _ i.succ_pos (Nat.succ_lt_succ hi)

end TwistedConjClasses

/-- **Shapiro's lemma for twisted centralizers.** Let `e` intertwine `F ^ m` with `τ`, for `m ≠ 0`,
and let `g ↦ (e g, e (F g), …, e (F ^ (m - 1) g))` be a bijection from `G` to `Q ^ m`. Then `e`
restricts to an isomorphism from the fixed subgroup of the inner twist `g ↦ b * F g * b⁻¹` to the
fixed subgroup of the inner twist of `τ` by the norm `e (b * F b * ⋯ * F ^ (m - 1) b)`. -/
noncomputable def fixedSubgroupConjCompEquiv (b : G) :
    ↥(fixedSubgroup ((MulAut.conj b : G →* G).comp F)) ≃*
      ↥(fixedSubgroup ((MulAut.conj (e (F.twistedNorm m b)) : Q →* Q).comp τ)) :=
  MulEquiv.ofBijective
    ((e.comp (Subgroup.subtype _)).codRestrict _ fun g ↦ by
      have hg := (mem_fixedSubgroup_conj_comp_iff_mul_mul_inv_eq F b g).mp g.property
      rw [mem_fixedSubgroup_conj_comp_iff_mul_mul_inv_eq, comp_apply, Subgroup.subtype_apply,
        ← apply_twistedNorm_mul_mul_inv hF, hg])
    ((Function.bijective_iff_existsUnique _).mpr fun h ↦ by
      obtain ⟨g, ⟨hgh, hg⟩, huniq⟩ := existsUnique_apply_eq_and_mul_mul_inv_eq hm hF he
        ((mem_fixedSubgroup_conj_comp_iff_mul_mul_inv_eq _ _ _).mp h.property)
      exact ⟨⟨g, (mem_fixedSubgroup_conj_comp_iff_mul_mul_inv_eq F b g).mpr hg⟩, Subtype.ext hgh,
        fun g' hg' ↦ Subtype.ext (huniq _ ⟨congrArg Subtype.val hg',
          (mem_fixedSubgroup_conj_comp_iff_mul_mul_inv_eq F b g').mp g'.property⟩)⟩)

/-- The isomorphism `MonoidHom.fixedSubgroupConjCompEquiv` is the restriction of `e`. -/
@[simp]
theorem coe_fixedSubgroupConjCompEquiv_apply (b : G)
    (g : fixedSubgroup ((MulAut.conj b : G →* G).comp F)) :
    (fixedSubgroupConjCompEquiv hm hF he b g : Q) = e g :=
  (rfl)

/-- The coordinates of the fixed point that corresponds to `h`: the `i`-th one is the conjugate
of `h` by the inverse of the image of the twisted norm of length `i`. -/
theorem apply_iterate_fixedSubgroupConjCompEquiv_symm_apply (b : G)
    (h : fixedSubgroup ((MulAut.conj (e (F.twistedNorm m b)) : Q →* Q).comp τ)) (i : ℕ) :
    e ((⇑F)^[i] ((fixedSubgroupConjCompEquiv hm hF he b).symm h)) =
      (e (F.twistedNorm i b))⁻¹ * h * e (F.twistedNorm i b) := by
  rw [F.iterate_apply_of_mem_fixedSubgroup_conj_comp (Subtype.prop _), map_mul, map_mul, map_inv,
    ← coe_fixedSubgroupConjCompEquiv_apply hm hF he b, MulEquiv.apply_symm_apply]

end Coinduced

section Centralizer

variable (F e) (hm : m ≠ 0) (hF : ∀ g, (⇑F)^[m] g = g)
  (he : Function.Bijective fun (g : G) (i : Fin m) ↦ e ((⇑F)^[i] g))

/-- **The fixed points of an inner twist of a cyclically split endomorphism.** Let `F^[m] = id` with
`m ≠ 0`, and let `e : G →* Q` be such that `y ↦ (e y, e (F y), …, e (F^(m - 1) y))` is a bijection
from `G` to `Q ^ m`. Then `e` restricts to an isomorphism from the fixed subgroup of the inner twist
`g ↦ x * F g * x⁻¹` to the centralizer in `Q` of the image of the twisted norm
`x * F x * ⋯ * F^(m - 1) x`. -/
noncomputable def fixedSubgroupConjCompEquivCentralizer (x : G) :
    ↥(fixedSubgroup ((MulAut.conj x : G →* G).comp F)) ≃*
      ↥(Subgroup.centralizer {e (F.twistedNorm m x)}) :=
  (fixedSubgroupConjCompEquiv (τ := .id Q) hm (fun g ↦ congrArg e (hF g)) he x).trans <|
    .subgroupCongr <| Subgroup.ext fun g ↦ by
      rw [mem_fixedSubgroup_conj_comp_iff_mul_eq_mul, Subgroup.mem_centralizer_singleton_iff,
        commute_iff_eq, id_apply, eq_comm]

/-- The isomorphism of `MonoidHom.fixedSubgroupConjCompEquivCentralizer` is the restriction
of `e`. -/
@[simp]
theorem coe_fixedSubgroupConjCompEquivCentralizer_apply (x : G)
    (g : fixedSubgroup ((MulAut.conj x : G →* G).comp F)) :
    (F.fixedSubgroupConjCompEquivCentralizer e hm hF he x g : Q) = e g :=
  (rfl)

/-- The coordinates of the fixed point that corresponds to `h`: the `i`-th one is the conjugate
of `h` by the inverse of the image of the twisted norm of length `i`. -/
theorem apply_iterate_fixedSubgroupConjCompEquivCentralizer_symm_apply (x : G)
    (h : Subgroup.centralizer {e (F.twistedNorm m x)}) (i : ℕ) :
    e ((⇑F)^[i] ((F.fixedSubgroupConjCompEquivCentralizer e hm hF he x).symm h)) =
      (e (F.twistedNorm i x))⁻¹ * h * e (F.twistedNorm i x) := by
  rw [fixedSubgroupConjCompEquivCentralizer, MulEquiv.symm_trans_apply,
    apply_iterate_fixedSubgroupConjCompEquiv_symm_apply, MulEquiv.subgroupCongr_symm_apply]

end Centralizer

end MonoidHom
