/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Nilpotent.Lemmas
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

/-!
# Subquotients of a module

For submodules `p` and `q` of a module `M` over a ring, the subquotient `p / q` is the quotient of
`p` by its elements that lie in `q`, Mathlib's `p ⧸ Submodule.comap p.subtype q`. For `q ≤ p` it is
the quotient of nested submodules; for ideals `J ≤ I` of a commutative ring `B` it is the quotient
`I / J`, a `B`-module and, by restricting scalars, a module over any ring `B` is an algebra over.

`Submodule.Subquotient p q` names this quotient. As an abbreviation it carries Mathlib's quotient
instances. Elaborated once for a module over a general ring, it also applies to ideals of rings for
which elaborating the quotient directly fails instance search, such as the cyclotomic completion
`TauCeti.CycloCompletion R S`, a subalgebra of a product of quotient rings. The graded piece
`TauCeti.GradedPiece F p` of an increasing filtration `F` is the subquotient of `F p` by
`F (p - 1)`.

## Main definitions

* `Submodule.Subquotient p q`: the quotient of `p` by its elements that lie in `q`.
* `Submodule.Subquotient.instAddCommGroup`: the quotient group structure, stated for the
  subquotient itself.
* `Submodule.Subquotient.map` is induced by a linear map preserving both submodules.
* `Submodule.Subquotient.congr` is the equivalence induced by a linear equivalence carrying one pair
  of submodules onto the other.
* `Submodule.Subquotient.equivOfEqBotOfEqTop`: the subquotient `⊤ / ⊥` of `M` is `M`.

## Main results

* `Submodule.Subquotient.mk_eq_zero_iff`: the class of an element of `p` vanishes exactly when the
  element lies in `q`.
* `Submodule.Subquotient.mk_eq_mk_iff`: two elements of `p` have the same class exactly when their
  difference lies in `q`.
* `Submodule.Subquotient.subsingleton_iff`: the subquotient `p / q` is zero exactly when `p ≤ q`.
* `Submodule.Subquotient.exact_map_id_map_id`: for `r ≤ q ≤ p`, the sequence
  `q / r → p / r → p / q` is exact; `Submodule.Subquotient.map_injective_iff` and
  `Submodule.Subquotient.map_surjective_iff` complete it to a short exact sequence.
* `Submodule.annihilator_subquotient`: the annihilator of `p / q` is the colon ideal of `q` and `p`,
  for any ring of scalars acting compatibly.
* `Submodule.infSubquotientEquivOfLeSup`: if `q ≤ p ≤ q ⊔ t`, then `(p ⊓ t) / (q ⊓ t) ≃ p / q`.
* `Submodule.quotientSubquotientEquiv`: a subquotient of `q ⧸ r`, for `r` a submodule of `q`, is the
  subquotient of `M` cut out by the preimages in `q`.
-/

public section

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The subquotient `p / q`: the quotient of `p` by its elements that lie in `q`. -/
abbrev Subquotient (p q : Submodule R M) : Type _ :=
  p ⧸ comap p.subtype q

namespace Subquotient

/-- A subquotient is an additive commutative group, by the quotient group structure. Stating the
instance for `p.Subquotient q` itself lets instance search find it for a family of subquotients,
such as the direct sum `⨁ a, TauCeti.GradedPiece F a` of the graded pieces of a filtration: there
the search for `Submodule.Quotient.addCommGroup` fails to unify the quotient of the bound family,
and with it the ring structure on the endomorphisms of the direct sum. -/
instance instAddCommGroup (p q : Submodule R M) : AddCommGroup (p.Subquotient q) :=
  inferInstance

variable {p q : Submodule R M}

/-- The class of an element of `p` in `p / q` vanishes exactly when the element lies in `q`. -/
theorem mk_eq_zero_iff (x : p) : (Quotient.mk x : p.Subquotient q) = 0 ↔ (x : M) ∈ q := by
  rw [Quotient.mk_eq_zero, mem_comap, subtype_apply]

/-- Two elements of `p` have the same class in `p / q` exactly when their difference lies in
`q`. -/
theorem mk_eq_mk_iff (x y : p) :
    (Quotient.mk x : p.Subquotient q) = Quotient.mk y ↔ (x : M) - y ∈ q := by
  rw [Quotient.eq, mem_comap, subtype_apply, Submodule.coe_sub]

/-- The subquotient `p / q` is zero exactly when `p` is contained in `q`. -/
protected theorem subsingleton_iff : Subsingleton (p.Subquotient q) ↔ p ≤ q :=
  Quotient.subsingleton_iff.trans comap_subtype_eq_top

/-- If `q = 0` and `p` is everything, the subquotient `p / q` is the whole module. -/
noncomputable def equivOfEqBotOfEqTop (hq : q = ⊥) (hp : p = ⊤) : p.Subquotient q ≃ₗ[R] M :=
  (subquotientEquivOfEqTop q hp).trans (quotEquivOfEqBot q hq)

@[simp]
theorem equivOfEqBotOfEqTop_mk (hq : q = ⊥) (hp : p = ⊤) (x : p) :
    equivOfEqBotOfEqTop hq hp (Quotient.mk x) = x := by
  rw [equivOfEqBotOfEqTop, LinearEquiv.trans_apply, subquotientEquivOfEqTop_mk,
    quotEquivOfEqBot_apply_mk]

@[simp]
theorem equivOfEqBotOfEqTop_symm_apply (hq : q = ⊥) (hp : p = ⊤) (x : M) :
    (equivOfEqBotOfEqTop hq hp).symm x = Quotient.mk ⟨x, hp ▸ mem_top⟩ :=
  (LinearEquiv.symm_apply_eq _).2 (equivOfEqBotOfEqTop_mk hq hp ⟨x, _⟩).symm

variable {N : Type*} [AddCommGroup N] [Module R N] {p' q' : Submodule R N}
  (f : M →ₗ[R] N) (hp : p ≤ p'.comap f) (hq : q ≤ q'.comap f)

/-- A linear map preserving the two submodules induces a map on subquotients.
Neither pair of submodules needs to be nested. -/
def map : p.Subquotient q →ₗ[R] p'.Subquotient q' :=
  mapQ _ _ (f.restrict fun _ hx ↦ hp hx) fun _ hx ↦ hq hx

@[simp]
theorem map_mk (x : p) :
    map f hp hq (Quotient.mk x) = Quotient.mk (⟨f x, hp x.property⟩ : p') := (rfl)

/-- The identity induces the identity on a subquotient. -/
@[simp]
theorem map_id (p q : Submodule R M) :
    map (p := p) (q := q) (p' := p) (q' := q) LinearMap.id le_rfl le_rfl = LinearMap.id := by
  ext x
  simp [map_mk]

/-- The zero map induces the zero map between any two subquotients. -/
@[simp]
theorem map_zero (p q : Submodule R M) (p' q' : Submodule R N) :
    map (p := p) (q := q) (p' := p') (q' := q') (0 : M →ₗ[R] N)
      (fun _ _ ↦ p'.zero_mem) (fun _ _ ↦ q'.zero_mem) = 0 := by
  ext x
  simp [map_mk]

/-- Passing to subquotients respects composition. -/
theorem map_comp {P : Type*} [AddCommGroup P] [Module R P] {p'' q'' : Submodule R P}
    (g : N →ₗ[R] P) (hp' : p' ≤ p''.comap g) (hq' : q' ≤ q''.comap g) :
    map (g.comp f) (hp.trans (comap_mono hp')) (hq.trans (comap_mono hq')) =
      (map g hp' hq').comp (map f hp hq) := by
  ext x
  simp [map_mk]

/-- Passing to subquotients is additive. -/
theorem map_add (g : M →ₗ[R] N) (hp' : p ≤ p'.comap g) (hq' : q ≤ q'.comap g) :
    map (f + g) (fun _ hx ↦ p'.add_mem (hp hx) (hp' hx))
        (fun _ hx ↦ q'.add_mem (hq hx) (hq' hx)) =
      map f hp hq + map g hp' hq' := by
  ext x
  simp [map_mk, ← Quotient.mk_add]

/-- A nilpotent endomorphism preserving both submodules is nilpotent on their subquotient. -/
theorem isNilpotent_map {u : Module.End R M} (h : IsNilpotent u) (hp : p ≤ p.comap u)
    (hq : q ≤ q.comap u) : IsNilpotent (map u hp hq) :=
  Module.End.IsNilpotent.mapQ _ (Module.End.isNilpotent.restrict hp h)

/-- A linear equivalence carrying `p` onto `p'` and `q` onto `q'` induces a linear equivalence
`p / q ≃ p' / q'`. -/
noncomputable def congr (e : M ≃ₗ[R] N) (hp : p.map (e : M →ₗ[R] N) = p')
    (hq : q.map (e : M →ₗ[R] N) = q') : p.Subquotient q ≃ₗ[R] p'.Subquotient q' :=
  (LinearMap.mapSubquotientEquivOfInjective (e : M →ₗ[R] N) e.injective q p).symm.trans
    (subquotientEquivOfEq _ _ _ _ hq hp)

/-- The equivalence of subquotients induced by `e` sends the class of `x` to the class of `e x`. -/
@[simp]
theorem congr_mk (e : M ≃ₗ[R] N) (hp : p.map (e : M →ₗ[R] N) = p')
    (hq : q.map (e : M →ₗ[R] N) = q') (x : p) :
    congr e hp hq (Quotient.mk x) = Quotient.mk ⟨e x, hp ▸ mem_map_of_mem x.property⟩ := by
  rw [congr, LinearEquiv.trans_apply, LinearMap.mapSubquotientEquivOfInjective_symm_apply,
    subquotientEquivOfEq_mk]
  exact congrArg _ (Subtype.ext (coe_equivMapOfInjective_apply _ e.injective _ x))

/-- As a linear map, the equivalence of subquotients induced by `e` is the induced map
`Submodule.Subquotient.map e`. -/
@[simp]
theorem coe_congr (e : M ≃ₗ[R] N) (hp : p.map (e : M →ₗ[R] N) = p')
    (hq : q.map (e : M →ₗ[R] N) = q') :
    (congr e hp hq : p.Subquotient q →ₗ[R] p'.Subquotient q') =
      map (e : M →ₗ[R] N) (map_le_iff_le_comap.1 hp.le) (map_le_iff_le_comap.1 hq.le) :=
  linearMap_qext _ <| LinearMap.ext fun x ↦ by simp

/-- The identity induces the identity equivalence on a subquotient. -/
@[simp]
theorem congr_refl (hp : p.map (LinearEquiv.refl R M : M →ₗ[R] M) = p := Submodule.map_id _)
    (hq : q.map (LinearEquiv.refl R M : M →ₗ[R] M) = q := Submodule.map_id _) :
    congr (.refl R M) hp hq = .refl R (p.Subquotient q) :=
  LinearEquiv.toLinearMap_injective <| by simp

/-- The inverse of the equivalence of subquotients induced by `e` is induced by `e.symm`. -/
@[simp]
theorem congr_symm (e : M ≃ₗ[R] N) (hp : p.map (e : M →ₗ[R] N) = p')
    (hq : q.map (e : M →ₗ[R] N) = q') :
    (congr e hp hq).symm =
      congr e.symm ((map_symm_eq_iff e).2 hp) ((map_symm_eq_iff e).2 hq) := by
  refine LinearEquiv.ext fun z ↦ (LinearEquiv.symm_apply_eq _).2 ?_
  induction z using Submodule.Quotient.induction_on with | _ x
  simp

/-- The equivalence of subquotients induced by a composite is the composite of the induced
equivalences. -/
theorem congr_trans {P : Type*} [AddCommGroup P] [Module R P] {p'' q'' : Submodule R P}
    (e : M ≃ₗ[R] N) (hp : p.map (e : M →ₗ[R] N) = p') (hq : q.map (e : M →ₗ[R] N) = q')
    (e' : N ≃ₗ[R] P) (hp' : p'.map (e' : N →ₗ[R] P) = p'') (hq' : q'.map (e' : N →ₗ[R] P) = q'') :
    congr (e.trans e') (by rw [LinearEquiv.coe_trans, Submodule.map_comp, hp, hp'])
        (by rw [LinearEquiv.coe_trans, Submodule.map_comp, hq, hq']) =
      (congr e hp hq).trans (congr e' hp' hq') := by
  ext z
  induction z using Submodule.Quotient.induction_on with | _ x
  simp

/-- The equivalence of subquotients induced by `e` conjugates the map induced by an endomorphism
`u` into the map induced by the conjugate of `u` by `e`. -/
theorem congr_conj_map {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {p q : Submodule R M} {p' q' : Submodule R N} (e : M ≃ₗ[R] N)
    (hp : p.map (e : M →ₗ[R] N) = p') (hq : q.map (e : M →ₗ[R] N) = q') {u : M →ₗ[R] M}
    (hup : p ≤ p.comap u) (huq : q ≤ q.comap u) (hup' : p' ≤ p'.comap (e.conj u))
    (huq' : q' ≤ q'.comap (e.conj u)) :
    (congr e hp hq).conj (map u hup huq) = map (e.conj u) hup' huq' := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨z, rfl⟩ := (congr e hp hq).surjective z
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  induction z using Submodule.Quotient.induction_on with | _ x
  simp [LinearEquiv.conj_apply_apply]

/-- The induced map is injective exactly when each element of `p` mapped into `q'`
already lies in `q`. -/
theorem map_injective_iff :
    Function.Injective (map f hp hq) ↔ p ⊓ q'.comap f ≤ q := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro hi x hx
    let y : p := ⟨x, hx.1⟩
    exact (mk_eq_zero_iff y).mp (hi _ (by
      rw [map_mk, mk_eq_zero_iff]
      exact hx.2))
  · intro hi z hz
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
    rw [map_mk, mk_eq_zero_iff] at hz
    exact (mk_eq_zero_iff x).mpr (hi ⟨x.property, hz⟩)

/-- The induced map is surjective exactly when `p'` lies in the sum of the image
of `p` and `q'`. -/
theorem map_surjective_iff :
    Function.Surjective (map f hp hq) ↔ p' ≤ p.map f ⊔ q' := by
  constructor
  · intro hs y hy
    obtain ⟨z, hz⟩ := hs (Quotient.mk ⟨y, hy⟩)
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
    rw [map_mk] at hz
    exact mem_sup.mpr ⟨f x, ⟨x, x.property, rfl⟩, y - f x,
      (mk_eq_mk_iff _ _).mp hz.symm, add_sub_cancel ..⟩
  · intro hs z
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective _ z
    obtain ⟨_, ⟨x, hx, rfl⟩, a, ha, he⟩ := mem_sup.mp (hs y.property)
    refine ⟨Quotient.mk ⟨x, hx⟩, ?_⟩
    rw [map_mk, eq_comm, mk_eq_mk_iff]
    simpa [← he] using ha

/-- **Exactness of nested subquotients**: for `r ≤ q ≤ p`, the sequence `q / r → p / r → p / q` of
maps induced by the identity is exact at `p / r`. -/
theorem exact_map_id_map_id {r : Submodule R M} (hqp : q ≤ p) (hrq : r ≤ q) :
    Function.Exact (map (p := q) (q := r) (p' := p) (q' := r) LinearMap.id hqp le_rfl)
      (map (p := p) (q := r) (p' := p) (q' := q) LinearMap.id le_rfl hrq) := by
  intro z
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  rw [map_mk, mk_eq_zero_iff]
  constructor
  · exact fun hx ↦ ⟨Quotient.mk ⟨x, hx⟩, by simp [map_mk]⟩
  · rintro ⟨w, hw⟩
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective _ w
    rw [map_mk, mk_eq_mk_iff] at hw
    simpa using q.sub_mem y.property (hrq hw)

end Subquotient

/-- **The annihilator of a subquotient.** A scalar kills `p / q` exactly when it maps `p` into `q`:
the annihilator is the colon ideal of `q` and `p`, as `Submodule.annihilator_quotient` says for a
quotient. The scalars may be any ring acting compatibly with `R`, such as a central subring. -/
theorem annihilator_subquotient {S : Type*} [Semiring S] [SMul S R] [Module S M]
    [IsScalarTower S R M] (p q : Submodule R M) :
    Module.annihilator S (p.Subquotient q) = (q.restrictScalars S).colon p := by
  ext s
  rw [Module.mem_annihilator, (mkQ_surjective _).forall, Subtype.forall, mem_colon]
  refine forall₂_congr fun x hx ↦ ?_
  rw [← LinearMap.map_smul_of_tower, mkQ_apply, Subquotient.mk_eq_zero_iff, coe_smul_of_tower,
    restrictScalars_mem]

/-- **Cutting a subquotient by a submodule.** If `q ≤ p ≤ q ⊔ t`, the inclusion of `p ⊓ t` in `p`
induces an isomorphism `(p ⊓ t) / (q ⊓ t) ≃ p / q`. This is the second isomorphism theorem
`LinearMap.quotientInfEquivSupQuotient` for `p ⊓ t` and `q`, whose sum is `p` by the modular
law. -/
noncomputable def infSubquotientEquivOfLeSup {p q t : Submodule R M} (hqp : q ≤ p)
    (hp : p ≤ q ⊔ t) : (p ⊓ t).Subquotient (q ⊓ t) ≃ₗ[R] p.Subquotient q :=
  (quotEquivOfEq _ _ (by rw [← comap_inf, inf_right_comm, inf_eq_right.mpr hqp])).trans <|
    (LinearMap.quotientInfEquivSupQuotient (p ⊓ t) q).trans <|
      subquotientEquivOfEq q _ q p rfl <| le_antisymm (sup_le inf_le_left hqp) <| by
        rw [sup_comm, inf_comm, ← sup_inf_assoc_of_le t hqp]
        exact le_inf hp le_rfl

/-- `Submodule.infSubquotientEquivOfLeSup` sends the class of `x ∈ p ⊓ t` to the class of `x`. -/
@[simp]
theorem infSubquotientEquivOfLeSup_apply_mk {p q t : Submodule R M} (hqp : q ≤ p)
    (hp : p ≤ q ⊔ t) (x : ↥(p ⊓ t)) :
    infSubquotientEquivOfLeSup hqp hp (Quotient.mk x) = Quotient.mk (inclusion inf_le_left x) := by
  rw [infSubquotientEquivOfLeSup, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    quotEquivOfEq_mk, LinearMap.quotientInfEquivSupQuotient_apply_mk, subquotientEquivOfEq_mk]
  -- Both sides are the class of `x`, viewed in `p`.
  rfl

/-- The inverse of `Submodule.infSubquotientEquivOfLeSup` sends the class of `x ∈ p ⊓ t` to the
class of `x`. -/
@[simp]
theorem infSubquotientEquivOfLeSup_symm_apply_mk {p q t : Submodule R M} (hqp : q ≤ p)
    (hp : p ≤ q ⊔ t) (x : ↥(p ⊓ t)) :
    (infSubquotientEquivOfLeSup hqp hp).symm (Quotient.mk (inclusion inf_le_left x)) =
      Quotient.mk x :=
  (LinearEquiv.symm_apply_eq _).mpr (infSubquotientEquivOfLeSup_apply_mk hqp hp x).symm

section Quotient

variable {q : Submodule R M} {r : Submodule R q} (A B : Submodule R (q ⧸ r))

/-- **Subquotients of `q ⧸ r` are subquotients of `M`.** For submodules `A` and `B` of `q ⧸ r`, the
subquotient of `M` cut out by the preimages of `A` and `B` in `q` is the subquotient cut out by `A`
and `B` themselves; for `A ≤ B` this is `B ⧸ A`. -/
noncomputable def quotientSubquotientEquiv :
    ((B.comap r.mkQ).map q.subtype).Subquotient ((A.comap r.mkQ).map q.subtype) ≃ₗ[R]
      B.Subquotient A :=
  (q.subtype.mapSubquotientEquivOfInjective q.injective_subtype _ _).trans
    (r.mkQ.comapSubquotientEquivOfSurjective r.mkQ_surjective _ _)

/-- `Submodule.quotientSubquotientEquiv` sends the class of a vector of `q` to the class of its
class in `q ⧸ r`. -/
@[simp]
theorem quotientSubquotientEquiv_mk (w : B.comap r.mkQ) :
    quotientSubquotientEquiv A B (Quotient.mk ⟨w, mem_map_of_mem w.property⟩) =
      Quotient.mk ⟨Quotient.mk w, w.property⟩ :=
  (congrArg _ (LinearMap.mapSubquotientEquivOfInjective_apply _ _ _ _ w)).trans
    (LinearMap.comapSubquotientEquivOfSurjective_apply _ _ _ _ w)

/-- The inverse of `Submodule.quotientSubquotientEquiv` sends the class of the class in `q ⧸ r` of a
vector of `q` to the class of this vector. -/
@[simp]
theorem quotientSubquotientEquiv_symm_mk (w : B.comap r.mkQ) :
    (quotientSubquotientEquiv A B).symm (Quotient.mk ⟨Quotient.mk w, w.property⟩) =
      Quotient.mk ⟨w, mem_map_of_mem w.property⟩ := by
  rw [← quotientSubquotientEquiv_mk, LinearEquiv.symm_apply_apply]

end Quotient

end Submodule
