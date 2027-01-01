/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import TauCeti.GroupTheory.QuotientGroup.Congr
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.GroupTheory.GroupAction.Quotient.Basic

/-!
# Equivariant maps out of a coset space

For a subgroup `H` of a group `G` and a `G`-set `S`, an equivariant map `G ⧸ H →[G] S` is
determined by the image of the base coset, and this image is a point of `S` fixed by `H`. This
describes the `G`-set maps out of a transitive `G`-set by their evaluation at one point, and it
computes the effect of a change of base point between two coset spaces.

## Main definitions

* `Subgroup.quotientLift`: the equivariant map `G ⧸ H →[G] S` sending the coset of `x` to `x • s`,
  for a point `s` fixed by `H`.
* `Subgroup.quotientMapₑ`: the map `G' ⧸ H' → G ⧸ H` induced by a homomorphism `f : G' →* G` with
  `f H' ≤ H`, as a map equivariant along `f`.
* `MonoidHom.mapCoset`: the induced map between coset spaces, equivariant
  for compatible changes of the acting monoids.
* `Subgroup.quotientMapOfLEMulActionHom`: for `H ≤ K`, the projection `G ⧸ H → G ⧸ K` as a map
  equivariant for an action on `G` that descends to both quotients.
* `Subgroup.quotientHomEquivFixedPoints`: evaluation at the base coset is a bijection between
  `G ⧸ H →[G] S` and the fixed points of `H` in `S`.

## Main results

* `Subgroup.quotientHom_ext`: equivariant maps out of `G ⧸ H` that agree at the base coset are
  equal.
* `Subgroup.range_quotientLift`, `Subgroup.quotientLift_injective_iff`: `quotientLift` has
  image the orbit of `s`, and it is injective exactly when `H` is the stabilizer of `s`.
* `Subgroup.quotientMapₑ_injective`, `Subgroup.quotientMapₑ_surjective`: criteria for the map of
  coset spaces induced by a homomorphism to be injective and surjective.
* `Subgroup.quotientMapₑ_injective_iff`: the induced map is injective exactly when `f⁻¹(H) ≤ H'`.
* `Subgroup.mk_mem_range_quotientMapₑ_iff`: if `H` lies in the range of `f`, then the image of the
  induced map consists of the cosets of the elements of the range of `f`.
* `Subgroup.quotientHomEquivFixedPoints_symm_apply_mk`: the inverse of the evaluation sends a
  fixed point `s` to the map `x H ↦ x • s`.
* `Subgroup.quotientHomEquivFixedPoints_comp`: the evaluation is natural in `S`.
* `Subgroup.mk_mem_fixedPoints_quotient_iff`: the coset of `g` is fixed by `K` in `G ⧸ H` exactly
  when `g⁻¹ k g ∈ H` for every `k ∈ K`.
* `Subgroup.quotientHomEquivFixedPoints_comp_quotientLift`: if `K` fixes the coset of `g` in
  `G ⧸ H`, then precomposing with the map `x K ↦ x g H` and evaluating at `K` is the same as
  evaluating at `H` and applying `g`.
* `Subgroup.quotientMapOfLE_smul`: for `H ≤ K`, the projection `G ⧸ H → G ⧸ K` is equivariant for
  every action on `G` that descends to both quotients.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section V.1.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G] (H K : Subgroup G) {S : Type*} [MulAction G S]

/-- The equivariant map `G ⧸ H →[G] S` sending the coset of `x` to `x • s`, for a point `s` of `S`
fixed by `H`. -/
def quotientLift (s : S) (hs : s ∈ MulAction.fixedPoints H S) : G ⧸ H →[G] S where
  toFun q := Quotient.liftOn' q (· • s) fun a b hab => by
    have hab' : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
    have h : (a⁻¹ * b) • s = s := MulAction.mem_fixedPoints.1 hs ⟨a⁻¹ * b, hab'⟩
    calc a • s = a • (a⁻¹ * b) • s := by rw [h]
      _ = b • s := by rw [smul_smul, mul_inv_cancel_left]
  map_smul' g q := Quotient.inductionOn q fun x => mul_smul g x s

variable {H} {s : S} {hs : s ∈ MulAction.fixedPoints H S}

/-- The map `quotientLift` sends the coset of `x` to `x • s`. -/
@[simp]
theorem quotientLift_mk (x : G) : H.quotientLift s hs (QuotientGroup.mk x) = x • s :=
  (rfl)

/-- The image of the map `x H ↦ x • s` is the orbit of `s`. -/
@[simp]
theorem range_quotientLift : Set.range (H.quotientLift s hs) = MulAction.orbit G s := by
  rw [TauCeti.range_eq_orbit (map_smul (H.quotientLift s hs)), quotientLift_mk, one_smul]

/-- The map `x H ↦ x • s` is injective if and only if `H` is the whole stabilizer of `s`. -/
theorem quotientLift_injective_iff :
    Function.Injective (H.quotientLift s hs) ↔ MulAction.stabilizer G s = H := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · simpa only [quotientLift_mk, one_smul, MulAction.stabilizer_quotient] using
      TauCeti.MulAction.stabilizer_eq_of_injective (x := QuotientGroup.mk 1) _ h
        fun g : G ↦ map_smul (H.quotientLift s hs) g _
  · rintro rfl
    -- By definition, `quotientLift` is here the map `MulAction.ofQuotientStabilizer G s`.
    exact MulAction.injective_ofQuotientStabilizer G s

/-- The map `G' ⧸ H' → G ⧸ H` of coset spaces induced by a homomorphism `f : G' →* G` that sends
`H'` into `H`. It is equivariant along `f`. The underlying map is the projection to
`G' ⧸ f⁻¹(H)` followed by `TauCeti.QuotientGroup.mapComap`. -/
def quotientMapₑ {G' : Type*} [Group G'] {H' : Subgroup G'} (f : G' →* G) (h : H' ≤ H.comap f) :
    G' ⧸ H' →ₑ[f] G ⧸ H where
  toFun := TauCeti.QuotientGroup.mapComap f H ∘ quotientMapOfLE h
  map_smul' g q := QuotientGroup.induction_on q fun x ↦ by
    simp only [Function.comp_apply, MulAction.Quotient.smul_mk, quotientMapOfLE_apply_mk,
      TauCeti.QuotientGroup.mapComap_mk, smul_eq_mul, map_mul]

@[simp]
theorem quotientMapₑ_mk {G' : Type*} [Group G'] {H' : Subgroup G'} (f : G' →* G)
    (h : H' ≤ H.comap f) (x : G') : H.quotientMapₑ f h (x : G' ⧸ H') = (f x : G ⧸ H) :=
  (congrArg (TauCeti.QuotientGroup.mapComap f H) (quotientMapOfLE_apply_mk h x)).trans
    (TauCeti.QuotientGroup.mapComap_mk f H x)

/-- The induced map of coset spaces is injective when `H'` is the whole preimage of `H`. -/
theorem quotientMapₑ_injective {G' : Type*} [Group G'] {H' : Subgroup G'} {f : G' →* G}
    (h : H' ≤ H.comap f) (h' : H.comap f ≤ H') : Function.Injective (H.quotientMapₑ f h) := by
  obtain rfl := h.antisymm h'
  refine (TauCeti.QuotientGroup.injective_mapComap f H).comp fun x y hxy ↦ ?_
  induction x using QuotientGroup.induction_on
  induction y using QuotientGroup.induction_on
  simpa only [quotientMapOfLE_apply_mk] using hxy

/-- The induced map of coset spaces is injective exactly when the preimage of `H` lies in `H'`. -/
theorem quotientMapₑ_injective_iff {G' : Type*} [Group G'] {H' : Subgroup G'} {f : G' →* G}
    (h : H' ≤ H.comap f) : Function.Injective (H.quotientMapₑ f h) ↔ H.comap f ≤ H' := by
  refine ⟨fun hinj g hg ↦ ?_, quotientMapₑ_injective h⟩
  have hg' : ((1 : G') : G' ⧸ H') = g := hinj <| by
    rw [quotientMapₑ_mk, quotientMapₑ_mk, QuotientGroup.eq]
    simpa using hg
  simpa using QuotientGroup.eq.1 hg'

/-- If `H` lies in the range of `f`, then the coset of `x` modulo `H` comes from `G' ⧸ H'` exactly
when `x` lies in the range of `f`. -/
theorem mk_mem_range_quotientMapₑ_iff {G' : Type*} [Group G'] {H' : Subgroup G'} {f : G' →* G}
    (h : H' ≤ H.comap f) (hH : H ≤ f.range) {x : G} :
    (x : G ⧸ H) ∈ Set.range (H.quotientMapₑ f h) ↔ x ∈ f.range := by
  constructor
  · rintro ⟨q, hq⟩
    induction q using QuotientGroup.induction_on with | H g =>
    rw [quotientMapₑ_mk, QuotientGroup.eq] at hq
    exact (f.range.mul_mem_cancel_left (inv_mem ⟨g, rfl⟩)).1 (hH hq)
  · rintro ⟨g, rfl⟩
    exact ⟨g, quotientMapₑ_mk f h g⟩

/-- The induced map of coset spaces is surjective when the image of `f` meets every coset of `H`. -/
theorem quotientMapₑ_surjective {G' : Type*} [Group G'] {H' : Subgroup G'} {f : G' →* G}
    (h : H' ≤ H.comap f) (hf : Function.Surjective fun x : G' ↦ (f x : G ⧸ H)) :
    Function.Surjective (H.quotientMapₑ f h) := fun q ↦
  (hf q).imp' _ fun _ hx ↦ (quotientMapₑ_mk f h _).trans hx

/-- Two equivariant maps out of `G ⧸ H` are equal if they agree at the base coset. -/
@[ext high]
theorem quotientHom_ext {f f' : G ⧸ H →[G] S}
    (h : f (QuotientGroup.mk 1) = f' (QuotientGroup.mk 1)) : f = f' :=
  MulActionHom.ext fun q => QuotientGroup.induction_on q fun x => by
    have hx : x • (QuotientGroup.mk 1 : G ⧸ H) = QuotientGroup.mk x :=
      congrFun QuotientGroup.smul_mk_one_eq_mk x
    rw [← hx, f.map_smul, f'.map_smul, h]

variable (H)

/-- The coset of `g` in `G ⧸ H` is fixed by `K` exactly when `g⁻¹ * k * g ∈ H` for each `k ∈ K`. -/
theorem mk_mem_fixedPoints_quotient_iff (g : G) :
    (QuotientGroup.mk g : G ⧸ H) ∈ MulAction.fixedPoints K (G ⧸ H) ↔
      ∀ k ∈ K, g⁻¹ * k * g ∈ H := by
  simp only [MulAction.mem_fixedPoints, Subtype.forall, Subgroup.smul_def,
    MulAction.Quotient.smul_mk, smul_eq_mul]
  refine forall₂_congr fun k _ => ?_
  rw [eq_comm, QuotientGroup.eq]
  simp only [mul_assoc]

variable (S)

/-- **Equivariant maps out of a coset space**: evaluation at the base coset is a bijection from
the equivariant maps `G ⧸ H →[G] S` to the points of `S` fixed by `H`. -/
def quotientHomEquivFixedPoints : (G ⧸ H →[G] S) ≃ MulAction.fixedPoints H S where
  toFun f := ⟨f (QuotientGroup.mk 1), fun h => by
    rw [Subgroup.smul_def, ← f.map_smul, ← Subgroup.smul_def,
      (mk_mem_fixedPoints_quotient_iff H H 1).2 (by simp) h]⟩
  invFun s := H.quotientLift s.val s.property
  left_inv _ := quotientHom_ext ((quotientLift_mk 1).trans (one_smul G _))
  right_inv _ := Subtype.ext ((quotientLift_mk 1).trans (one_smul G _))

variable {H S}

@[simp]
theorem coe_quotientHomEquivFixedPoints_apply (f : G ⧸ H →[G] S) :
    (H.quotientHomEquivFixedPoints S f : S) = f (QuotientGroup.mk 1) :=
  (rfl)

@[simp]
theorem quotientHomEquivFixedPoints_symm_apply_mk (s : MulAction.fixedPoints H S) (x : G) :
    (H.quotientHomEquivFixedPoints S).symm s (QuotientGroup.mk x) = x • (s : S) :=
  (rfl)

/-- The inverse of the evaluation sends a fixed point `s` to `quotientLift s`. -/
theorem quotientHomEquivFixedPoints_symm_apply (s : MulAction.fixedPoints H S) :
    (H.quotientHomEquivFixedPoints S).symm s = H.quotientLift s.val s.property :=
  (rfl)

/-- The evaluation `quotientHomEquivFixedPoints` is natural in the `G`-set `S`. -/
theorem quotientHomEquivFixedPoints_comp {T : Type*} [MulAction G T] (φ : S →[G] T)
    (f : G ⧸ H →[G] S) :
    (H.quotientHomEquivFixedPoints T (φ.comp f) : T) = φ (H.quotientHomEquivFixedPoints S f : S) :=
  (rfl)

/-- **Change of base point**: let `K` fix the coset of `g` in `G ⧸ H`, so that `x K ↦ x g H` is an
equivariant map `G ⧸ K →[G] G ⧸ H`. For an equivariant map `f : G ⧸ H →[G] S`, the value at `K`
of the composite is `g` applied to the value of `f` at `H`. -/
theorem quotientHomEquivFixedPoints_comp_quotientLift (g : G)
    (hg : (QuotientGroup.mk g : G ⧸ H) ∈ MulAction.fixedPoints K (G ⧸ H)) (f : G ⧸ H →[G] S) :
    (K.quotientHomEquivFixedPoints S (f.comp (K.quotientLift _ hg)) : S) =
      g • (H.quotientHomEquivFixedPoints S f : S) := by
  simp only [coe_quotientHomEquivFixedPoints_apply, MulActionHom.comp_apply, quotientLift_mk,
    one_smul]
  rw [← f.map_smul]
  exact congrArg f (congrFun QuotientGroup.smul_mk_one_eq_mk g).symm

/-- For `L ≤ L'`, the projection `G ⧸ L → G ⧸ L'` is equivariant for every action on `G` that
descends to both quotients. -/
@[simp]
theorem quotientMapOfLE_smul {M : Type*} [Monoid M] [MulAction M G] {L L' : Subgroup G}
    [MulAction.QuotientAction M L] [MulAction.QuotientAction M L'] (h : L ≤ L') (m : M)
    (q : G ⧸ L) : quotientMapOfLE h (m • q) = m • quotientMapOfLE h q := by
  induction q using QuotientGroup.induction_on
  simp only [MulAction.Quotient.smul_mk, quotientMapOfLE_apply_mk]

variable (M : Type*) [Monoid M] [MulAction M G] {L L' : Subgroup G}
  [MulAction.QuotientAction M L] [MulAction.QuotientAction M L']

/-- For `L ≤ L'`, the projection `G ⧸ L → G ⧸ L'` as an equivariant map, for an action of `M` on `G`
that descends to both quotients. -/
def quotientMapOfLEMulActionHom (h : L ≤ L') : G ⧸ L →[M] G ⧸ L' where
  toFun := quotientMapOfLE h
  map_smul' := quotientMapOfLE_smul h

/-- The underlying map of `quotientMapOfLEMulActionHom` is `quotientMapOfLE`. -/
@[simp]
theorem coe_quotientMapOfLEMulActionHom (h : L ≤ L') :
    ⇑(quotientMapOfLEMulActionHom M h) = quotientMapOfLE h :=
  (rfl)

end Subgroup

namespace MonoidHom

variable {H G : Type*} [Monoid H] [Group G]
variable {H' G' : Type*} [Monoid H'] [Group G']
  (a : H →* H') (γ : G →* G') {φ : H →* G} {φ' : H' →* G'}
  {S : Subgroup G} {S' : Subgroup G'}
  (hφ : ∀ h, γ (φ h) = φ' (a h)) (hr : S ≤ S'.comap γ)

/-- The induced map on cosets, equivariant for the change of left labels. -/
def mapCoset :
    letI := MulAction.compHom (G ⧸ S) φ
    letI := MulAction.compHom (G' ⧸ S') φ'
    G ⧸ S →ₑ[a] G' ⧸ S' := by
  letI := MulAction.compHom (G ⧸ S) φ
  letI := MulAction.compHom (G' ⧸ S') φ'
  exact {
    toFun := S'.quotientMapₑ γ hr
    map_smul' h q := by
      rw [MulAction.compHom_smul_def, MulAction.compHom_smul_def, map_smulₛₗ, hφ] }

@[simp↓]
theorem mapCoset_mk (g : G) :
    mapCoset a γ hφ hr (QuotientGroup.mk g) = QuotientGroup.mk (γ g) := by
  unfold mapCoset
  exact Subgroup.quotientMapₑ_mk _ _ _

end MonoidHom
