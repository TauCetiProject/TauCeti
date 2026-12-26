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
  rw [← Fin.partialProd_init, lastFamily, Fin.init_snoc, Fin.partialProd_const, one_pow]

private theorem partialProd_lastFamily_last {n : ℕ} {τ : Monoid.End Q} :
    Fin.partialProd (lastFamily n τ) (Fin.last (n + 1)) = τ := by
  rw [Fin.partialProd_last_eq_init_mul, lastFamily, Fin.init_snoc, Fin.partialProd_const, one_pow,
    one_mul, Fin.snoc_last]

/-- The coordinates `g ↦ (e g, e (F g), …, e (F ^ (m - 1) g))`, as an isomorphism of groups. -/
private noncomputable def coordEquiv
    (he : Function.Bijective fun (g : G) (i : Fin m) ↦ e ((⇑F)^[i] g)) : G ≃* (Fin m → Q) :=
  .mk' (.ofBijective _ he) fun g h ↦ funext fun i ↦ by
    simp only [Equiv.ofBijective_apply, iterate_map_mul, map_mul, Pi.mul_apply]

/-- The defining formula of `coordEquiv`. -/
private theorem coordEquiv_apply
    (he : Function.Bijective fun (g : G) (i : Fin m) ↦ e ((⇑F)^[i] g)) (g : G) :
    coordEquiv he g = fun i : Fin m ↦ e ((⇑F)^[i] g) :=
  (rfl)

/-- The coordinates turn `F` into the cyclic shift. -/
private theorem coordEquiv_comp {n : ℕ} {τ : Monoid.End Q}
    (hF : ∀ g, e ((⇑F)^[n + 1] g) = τ (e g))
    (he : Function.Bijective fun (g : G) (i : Fin (n + 1)) ↦ e ((⇑F)^[i] g)) :
    (coordEquiv he : G →* _).comp F =
      (cyclicShift (lastFamily n τ)).comp (coordEquiv he : G →* _) := by
  refine MonoidHom.ext fun g ↦ funext fun i ↦ ?_
  simp only [comp_apply, MonoidHom.coe_ofClass, cyclicShift_apply, coordEquiv_apply,
    finRotate_apply, ← Function.iterate_succ_apply]
  cases i using Fin.lastCases with
  | last =>
    rw [lastFamily_last, Fin.last_add_one, Fin.val_zero, Function.iterate_zero_apply, Fin.val_last,
      Nat.succ_eq_add_one, hF]
  | cast i =>
    rw [lastFamily_castSucc, Fin.coeSucc_eq_succ, Fin.val_succ, FunLike.coe_one_eq_id, id_eq,
      Fin.val_castSucc]

private theorem familyTwistedProd_coordEquiv {n : ℕ} (τ : Monoid.End Q)
    (he : Function.Bijective fun (g : G) (i : Fin (n + 1)) ↦ e ((⇑F)^[i] g)) (b : G) :
    familyTwistedProd (lastFamily n τ) (coordEquiv he b) = e (F.twistedNorm (n + 1) b) := by
  have h (i : Fin (n + 1)) (x : Q) : Fin.partialProd (lastFamily n τ) i.castSucc x = x := by
    rw [partialProd_lastFamily_castSucc, FunLike.coe_one_eq_id, id_eq]
  simp only [coordEquiv_apply, familyTwistedProd_def, h, twistedNorm_eq_list_prod_iterate,
    map_list_prod, List.map_map, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range,
    Function.comp_def]

variable (hm : m ≠ 0) (hF : ∀ g, e ((⇑F)^[m] g) = τ (e g))
  (he : Function.Bijective fun (g : G) (i : Fin m) ↦ e ((⇑F)^[i] g))

namespace TwistedConjClasses

include hm he in
/-- **Shapiro's lemma for twisted conjugacy classes**: in the coinduced case the norm is a bijection
from the `F`-twisted conjugacy classes of `G` to the `τ`-twisted conjugacy classes of `Q`. -/
theorem norm_bijective : Function.Bijective (norm hF) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  -- In the coordinates given by `he` the norm is the twisted product for the cyclic shift.
  convert ((congr (coordEquiv he) (coordEquiv_comp hF he)).trans
    (cyclicShiftTwistedConjClassesEquiv partialProd_lastFamily_last)).bijective using 1
  funext c
  obtain ⟨b, rfl⟩ := mk_surjective F c
  rw [norm_mk, Equiv.trans_apply, congr_mk, cyclicShiftTwistedConjClassesEquiv_mk,
    familyTwistedProd_coordEquiv τ]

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
  have h (n : ℕ) (hn : n + 1 ≤ m) : e (F.twistedNorm (n + 1) b) = a := by
    induction n with
    | zero => simpa using hb
    | succ n ih =>
      rw [twistedNorm_succ', map_mul, ih (Nat.le_of_succ_le hn), hb' _ n.succ_pos hn, mul_one]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [Equiv.symm_apply_eq, normEquiv_apply, norm_mk, h n le_rfl]

end TwistedConjClasses

/-- **Shapiro's lemma for twisted centralizers.** Let `e` intertwine `F ^ m` with `τ`, for `m ≠ 0`,
and let `g ↦ (e g, e (F g), …, e (F ^ (m - 1) g))` be a bijection from `G` to `Q ^ m`. Then `e`
restricts to an isomorphism from the fixed subgroup of the inner twist `g ↦ b * F g * b⁻¹` to the
fixed subgroup of the inner twist of `τ` by the norm `e (b * F b * ⋯ * F ^ (m - 1) b)`. -/
noncomputable def fixedSubgroupConjCompEquiv (b : G) :
    ↥(fixedSubgroup ((MulAut.conj b : G →* G).comp F)) ≃*
      ↥(fixedSubgroup ((MulAut.conj (e (F.twistedNorm m b)) : Q →* Q).comp τ)) :=
  match m, hm, hF, he with
  | n + 1, _, hF, he =>
    (fixedSubgroupCongr (coordEquiv he)
      (comp_conj_comp_of_comp_eq _ (coordEquiv_comp hF he) b)).trans <|
    (MulEquiv.subgroupCongr (stabilizer_twistedConjAction _ _).symm).trans <|
    (cyclicShiftStabilizerEquiv partialProd_lastFamily_last (coordEquiv he b)).trans <|
    .subgroupCongr <| by
      rw [stabilizer_twistedConjAction, familyTwistedProd_coordEquiv τ]

/-- The isomorphism `MonoidHom.fixedSubgroupConjCompEquiv` is the restriction of `e`. -/
@[simp]
theorem coe_fixedSubgroupConjCompEquiv_apply (b : G)
    (g : fixedSubgroup ((MulAut.conj b : G →* G).comp F)) :
    (fixedSubgroupConjCompEquiv hm hF he b g : Q) = e g := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  simp [fixedSubgroupConjCompEquiv, coordEquiv_apply]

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
    (F.fixedSubgroupConjCompEquivCentralizer e hm hF he x g : Q) = e g := by
  rw [fixedSubgroupConjCompEquivCentralizer, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    coe_fixedSubgroupConjCompEquiv_apply]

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
