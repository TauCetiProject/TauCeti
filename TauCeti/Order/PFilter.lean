/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.PFilter
public import Mathlib.Order.UpperLower.Closure

/-!
# Order-filter adapters and transport

This file develops general helpers and functorial transport for Mathlib's `Order.PFilter`:

* `Order.PFilter.exists_mem_lowerClosure_iff`,
  `Order.PFilter.exists_mem_iff_exists_le_mem_of_isLowerSet`:
  meeting downward closures and localizing lower-set intersections below a condition in a filter.
* `Order.PFilter.map`: push a filter forward along a monotone map by taking the upward closure of
  its image, with order law `Order.PFilter.map_le_iff` and identity and composition laws
  `Order.PFilter.map_id` and `Order.PFilter.map_map`.
* `Order.PFilter.comap`: pull a filter back along a monotone map under nonemptiness and
  `Order.PFilter.PreimageDirected`, with round-trip identities `Order.PFilter.map_comap` and
  `Order.PFilter.comap_map`.
* `Order.PFilter.restrictIic`, `Order.PFilter.extendIic`: restrict a filter containing `p₀` to
  `Set.Iic p₀` and extend a filter on `Set.Iic p₀` back to `P`, with round-trip identities
  `Order.PFilter.restrictIic_extendIic` and `Order.PFilter.extendIic_restrictIic`.
* `OrderIso.mapPFilter`: the order isomorphism on `Order.PFilter` induced by an order isomorphism.
-/

public section

open Set

universe u v w

namespace Order.PFilter

section Preorder

variable {P : Type u} [Preorder P]

/-- A filter meets a set `A` if and only if it meets the downward closure `lowerClosure A`. -/
theorem exists_mem_lowerClosure_iff (G : PFilter P) (A : Set P) :
    (∃ p ∈ G, p ∈ (lowerClosure A : Set P)) ↔ ∃ q ∈ G, q ∈ A := by
  refine ⟨fun ⟨p, hpG, hp⟩ ↦ ?_, fun ⟨q, hqG, hqA⟩ ↦ ⟨q, hqG, subset_lowerClosure hqA⟩⟩
  obtain ⟨q, hqA, hpq⟩ := mem_lowerClosure.1 hp
  exact ⟨q, G.mem_of_le hpq hpG, hqA⟩

/-- A filter `G` meets a lower set `D` if and only if it meets `D` below any condition `p ∈ G`. -/
theorem exists_mem_iff_exists_le_mem_of_isLowerSet (G : PFilter P) {D : Set P} (hD : IsLowerSet D)
    {p : P} (hp : p ∈ G) : (∃ q ∈ G, q ∈ D) ↔ ∃ r ∈ G, r ≤ p ∧ r ∈ D := by
  refine ⟨fun ⟨q, hqG, hqD⟩ ↦ ?_, fun ⟨r, hrG, _, hrD⟩ ↦ ⟨r, hrG, hrD⟩⟩
  obtain ⟨r, hrG, hrp, hrq⟩ := G.directed p hp q hqG
  exact ⟨r, hrG, hrp, hD hrq hqD⟩

end Preorder

section MapComap

variable {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]

/-- Push a filter forward along a monotone map by taking the upward closure of its image. -/
def map (f : P →o Q) (G : PFilter P) : PFilter Q :=
  IsPFilter.toPFilter <| IsPFilter.of_def
    (F := (upperClosure (f '' (G : Set P)) : Set Q))
    (let ⟨p, hpG⟩ := G.nonempty; ⟨f p, subset_upperClosure (mem_image_of_mem f hpG)⟩)
    (fun _ h₁ _ h₂ ↦
      let ⟨_, ⟨p₁, hp₁, rfl⟩, h₁⟩ := mem_upperClosure.1 h₁
      let ⟨_, ⟨p₂, hp₂, rfl⟩, h₂⟩ := mem_upperClosure.1 h₂
      let ⟨r, hrG, hr₁, hr₂⟩ := G.directed p₁ hp₁ p₂ hp₂
      ⟨f r, subset_upperClosure (mem_image_of_mem f hrG), (f.monotone hr₁).trans h₁,
        (f.monotone hr₂).trans h₂⟩)
    (fun hle h ↦ (upperClosure _).upper hle h)

/-- The underlying set of `G.map f` is the upward closure of `f '' G`. -/
theorem coe_map (f : P →o Q) (G : PFilter P) :
    (G.map f : Set Q) = upperClosure (f '' (G : Set P)) := by
  rfl

/-- Membership in `G.map f`. -/
@[simp]
theorem mem_map_iff (f : P →o Q) (G : PFilter P) (q : Q) :
    q ∈ G.map f ↔ ∃ p ∈ G, f p ≤ q := by
  rw [← SetLike.mem_coe, coe_map, SetLike.mem_coe, mem_upperClosure]
  simp only [mem_image, exists_exists_and_eq_and, SetLike.mem_coe]

/-- `G.map f` is the least filter containing `f '' G`. -/
theorem map_le_iff (f : P →o Q) (G : PFilter P) (H : PFilter Q) :
    G.map f ≤ H ↔ ∀ p ∈ G, f p ∈ H :=
  ⟨fun h p hpG ↦ h ((mem_map_iff f G (f p)).2 ⟨p, hpG, le_rfl⟩),
    fun h _ hq ↦ let ⟨p, hpG, hpq⟩ := (mem_map_iff f G _).1 hq; H.mem_of_le hpq (h p hpG)⟩

/-- Pushing forward along the identity order homomorphism leaves a filter unchanged. -/
@[simp]
theorem map_id (G : PFilter P) : G.map OrderHom.id = G := by
  refine SetLike.coe_injective <| Set.ext fun p ↦ ?_
  simp only [SetLike.mem_coe, mem_map_iff, OrderHom.id_coe, id_eq]
  exact ⟨fun ⟨q, hqG, hqp⟩ ↦ G.mem_of_le hqp hqG, fun hpG ↦ ⟨p, hpG, le_rfl⟩⟩

/-- Pushing forward along a composition of order homomorphisms agrees with iterating `map`. -/
@[simp]
theorem map_map {R : Type w} [Preorder R] (f : Q →o R) (g : P →o Q) (G : PFilter P) :
    (G.map g).map f = G.map (f.comp g) := by
  refine SetLike.coe_injective <| Set.ext fun r ↦ ?_
  simp only [SetLike.mem_coe, mem_map_iff, OrderHom.comp_coe, Function.comp_apply]
  exact ⟨fun ⟨q, ⟨p, hpG, hgp⟩, hqr⟩ ↦ ⟨p, hpG, (f.monotone hgp).trans hqr⟩,
    fun ⟨p, hpG, hfg⟩ ↦ ⟨g p, ⟨p, hpG, le_rfl⟩, hfg⟩⟩

/-- An order embedding reflects membership in the pushed-forward filter `G.map f.toOrderHom`. -/
@[simp 1100]
theorem apply_mem_map_iff (f : P ↪o Q) (G : PFilter P) (p : P) :
    f p ∈ G.map f.toOrderHom ↔ p ∈ G :=
  ⟨fun h ↦ let ⟨_, hrG, hrp⟩ := (mem_map_iff _ _ _).1 h
    G.mem_of_le (f.map_rel_iff.1 hrp) hrG,
    fun hpG ↦ (mem_map_iff _ _ _).2 ⟨p, hpG, le_rfl⟩⟩

/-- The preimage of `H` under `f` is downward directed. -/
def PreimageDirected (H : PFilter Q) (f : P →o Q) : Prop :=
  ∀ p₁ p₂, f p₁ ∈ H → f p₂ ∈ H → ∃ r, f r ∈ H ∧ r ≤ p₁ ∧ r ≤ p₂

/-- Unfolding lemma for `PreimageDirected`. -/
theorem preimageDirected_iff (H : PFilter Q) (f : P →o Q) :
    H.PreimageDirected f ↔ ∀ p₁ p₂, f p₁ ∈ H → f p₂ ∈ H → ∃ r, f r ∈ H ∧ r ≤ p₁ ∧ r ≤ p₂ :=
  Iff.rfl

/-- Pull a filter back along a monotone map, given that its preimage is nonempty and downward
directed. -/
def comap (f : P →o Q) (H : PFilter Q) (hne : ∃ p, f p ∈ H)
    (hdir : H.PreimageDirected f) :
    PFilter P :=
  IsPFilter.toPFilter <| IsPFilter.of_def
    (F := f ⁻¹' (H : Set Q))
    hne
    (fun p₁ hp₁ p₂ hp₂ ↦ (preimageDirected_iff H f).1 hdir p₁ p₂ hp₁ hp₂)
    (fun hle hp ↦ H.mem_of_le (f.monotone hle) hp)

/-- The underlying set of `H.comap f hne hdir` is the preimage `f ⁻¹' H`. -/
@[simp]
theorem coe_comap (f : P →o Q) (H : PFilter Q) (hne : ∃ p, f p ∈ H)
    (hdir : H.PreimageDirected f) :
    (H.comap f hne hdir : Set P) = f ⁻¹' (H : Set Q) := by
  rfl

/-- Membership in `H.comap f hne hdir`. -/
@[simp]
theorem mem_comap_iff (f : P →o Q) (H : PFilter Q) (hne : ∃ p, f p ∈ H)
    (hdir : H.PreimageDirected f) (p : P) :
    p ∈ H.comap f hne hdir ↔ f p ∈ H := by
  rfl

/-- Pulling back along `f` and pushing forward along `f` recovers `H` when every member of `H`
lies above some `f p ∈ H`. -/
theorem map_comap (f : P →o Q) (H : PFilter Q) (hne : ∃ p, f p ∈ H)
    (hdir : H.PreimageDirected f)
    (hloc : ∀ q ∈ H, ∃ p, f p ∈ H ∧ f p ≤ q) :
    (H.comap f hne hdir).map f = H := by
  ext q
  refine ⟨fun hq ↦ ?_, fun hqH ↦ ?_⟩
  · obtain ⟨p, hpH, hpq⟩ := (mem_map_iff _ _ _).1 hq
    exact H.mem_of_le hpq hpH
  · obtain ⟨p, hpH, hpq⟩ := hloc q hqH
    exact (mem_map_iff _ _ _).2 ⟨p, hpH, hpq⟩

/-- Pushing forward along `f` and pulling back along `f` recovers `G` when `f` reflects membership
in `G.map f`. -/
theorem comap_map (f : P →o Q) (G : PFilter P) (hne : ∃ p, f p ∈ G.map f)
    (hdir : (G.map f).PreimageDirected f)
    (hpre : ∀ p, f p ∈ G.map f → p ∈ G) :
    (G.map f).comap f hne hdir = G := by
  ext p
  exact ⟨fun hp ↦ hpre p hp, fun hpG ↦ (mem_map_iff _ _ _).2 ⟨p, hpG, le_rfl⟩⟩

end MapComap

section Restriction

variable {P : Type u} [Preorder P]

/-- Restrict a filter `G` containing `p₀` to the sub-preorder `Set.Iic p₀`. -/
def restrictIic {p₀ : P} (G : PFilter P) (hp₀ : p₀ ∈ G) : PFilter (Set.Iic p₀) :=
  G.comap (OrderHom.Subtype.val (· ≤ p₀)) ⟨⟨p₀, le_rfl⟩, hp₀⟩ <|
    (preimageDirected_iff G _).2 fun a b ha hb ↦ by
      obtain ⟨r, hrG, hra, hrb⟩ := G.directed a.val ha b.val hb
      exact ⟨⟨r, hra.trans a.property⟩, hrG, Subtype.coe_le_coe.1 hra, Subtype.coe_le_coe.1 hrb⟩

/-- Membership in `G.restrictIic hp₀`. -/
@[simp]
theorem mem_restrictIic_iff {p₀ : P} (G : PFilter P) (hp₀ : p₀ ∈ G) (a : Set.Iic p₀) :
    a ∈ G.restrictIic hp₀ ↔ a.val ∈ G :=
  mem_comap_iff (OrderHom.Subtype.val (· ≤ p₀)) G _ _ a

/-- Extend a filter on `Set.Iic p₀` to a filter on `P` containing `p₀`. -/
def extendIic {p₀ : P} (H : PFilter (Set.Iic p₀)) : PFilter P :=
  H.map (OrderHom.Subtype.val (· ≤ p₀))

/-- `H.extendIic` is `H.map` along `OrderHom.Subtype.val (· ≤ p₀)`. -/
theorem extendIic_eq_map {p₀ : P} (H : PFilter (Set.Iic p₀)) :
    H.extendIic = H.map (OrderHom.Subtype.val (· ≤ p₀)) := by
  rfl

/-- Membership in `H.extendIic`. -/
@[simp]
theorem mem_extendIic_iff {p₀ : P} (H : PFilter (Set.Iic p₀)) (q : P) :
    q ∈ H.extendIic ↔ ∃ a ∈ H, a.val ≤ q :=
  mem_map_iff _ _ _

/-- `p₀` belongs to `H.extendIic`. -/
theorem mem_extendIic_self {p₀ : P} (H : PFilter (Set.Iic p₀)) :
    p₀ ∈ H.extendIic :=
  let ⟨a, haH⟩ := H.nonempty
  (mem_extendIic_iff H p₀).2 ⟨a, haH, a.property⟩

/-- Extending a filter on `Set.Iic p₀` to `P` and restricting back below `p₀` recovers `H`. -/
theorem restrictIic_extendIic {p₀ : P} (H : PFilter (Set.Iic p₀)) :
    H.extendIic.restrictIic H.mem_extendIic_self = H :=
  comap_map (OrderHom.Subtype.val (· ≤ p₀)) H _ _ fun a ha ↦ by
    obtain ⟨b, hbH, hba⟩ := (mem_extendIic_iff H a.val).1 ha
    exact H.mem_of_le (Subtype.coe_le_coe.1 hba) hbH

/-- Restricting a filter `G` containing `p₀` to `Set.Iic p₀` and extending back to `P` recovers
`G`. -/
theorem extendIic_restrictIic {p₀ : P} (G : PFilter P) (hp₀ : p₀ ∈ G) :
    (G.restrictIic hp₀).extendIic = G :=
  map_comap (OrderHom.Subtype.val (· ≤ p₀)) G _ _ fun q hqG ↦
    let ⟨r, hrG, hrp₀, hrq⟩ := G.directed p₀ hp₀ q hqG
    ⟨⟨r, hrp₀⟩, hrG, hrq⟩

end Restriction

end Order.PFilter

namespace OrderIso

variable {P : Type u} {Q : Type v} {R : Type w} [Preorder P] [Preorder Q] [Preorder R]

private theorem mem_map_orderIso (e : P ≃o Q) (G : Order.PFilter P) (q : Q) :
    q ∈ G.map e.toOrderEmbedding.toOrderHom ↔ e.symm q ∈ G :=
  ⟨fun h ↦ let ⟨_, hpG, hpq⟩ := (Order.PFilter.mem_map_iff _ _ _).1 h
    G.mem_of_le (e.le_symm_apply.2 hpq) hpG,
    fun hqG ↦ (Order.PFilter.mem_map_iff _ _ _).2 ⟨e.symm q, hqG, (e.apply_symm_apply q).le⟩⟩

/-- Transport an order filter along an order isomorphism. -/
def mapPFilter (e : P ≃o Q) : Order.PFilter P ≃o Order.PFilter Q where
  toFun G := G.map e.toOrderEmbedding.toOrderHom
  invFun H := H.map e.symm.toOrderEmbedding.toOrderHom
  left_inv G := SetLike.coe_injective <| Set.ext fun p ↦ by
    rw [SetLike.mem_coe, SetLike.mem_coe, mem_map_orderIso, mem_map_orderIso,
      e.symm_symm, e.symm_apply_apply]
  right_inv H := SetLike.coe_injective <| Set.ext fun q ↦ by
    rw [SetLike.mem_coe, SetLike.mem_coe, mem_map_orderIso, mem_map_orderIso,
      e.symm_symm, e.apply_symm_apply]
  map_rel_iff' {G₁ G₂} := by
    refine ⟨fun h p hp ↦ ?_, fun h q hq ↦ ?_⟩
    · have hp' : e p ∈ G₂.map e.toOrderEmbedding.toOrderHom :=
        h ((Order.PFilter.mem_map_iff _ _ _).2 ⟨p, hp, le_rfl⟩)
      exact e.symm_apply_apply p ▸ (mem_map_orderIso e G₂ (e p)).1 hp'
    · exact (mem_map_orderIso e G₂ q).2 (h ((mem_map_orderIso e G₁ q).1 hq))

/-- Evaluating `e.mapPFilter G` yields `G.map e.toOrderEmbedding.toOrderHom`. -/
theorem mapPFilter_apply (e : P ≃o Q) (G : Order.PFilter P) :
    e.mapPFilter G = G.map e.toOrderEmbedding.toOrderHom := by
  rfl

/-- Membership in `e.mapPFilter G` reduces to membership of `e.symm q` in `G`. -/
@[simp]
theorem mem_mapPFilter_iff (e : P ≃o Q) (G : Order.PFilter P) (q : Q) :
    q ∈ e.mapPFilter G ↔ e.symm q ∈ G := by
  rw [mapPFilter_apply]
  exact mem_map_orderIso e G q

/-- The underlying set of `e.mapPFilter G` is the image `e '' G`. -/
@[simp]
theorem coe_mapPFilter (e : P ≃o Q) (G : Order.PFilter P) :
    (e.mapPFilter G : Set Q) = e '' (G : Set P) := by
  ext q
  simp [← e.eq_symm_apply]

/-- The inverse of `e.mapPFilter` is `e.symm.mapPFilter`. -/
@[simp]
theorem mapPFilter_symm (e : P ≃o Q) : e.mapPFilter.symm = e.symm.mapPFilter := by
  refine RelIso.ext fun H ↦ e.mapPFilter.injective ?_
  rw [e.mapPFilter.apply_symm_apply, mapPFilter_apply, mapPFilter_apply, Order.PFilter.map_map]
  have hcomp : e.toOrderEmbedding.toOrderHom.comp e.symm.toOrderEmbedding.toOrderHom =
      OrderHom.id := OrderHom.ext _ _ (funext e.apply_symm_apply)
  rw [hcomp, Order.PFilter.map_id]

/-- `mapPFilter` sends `OrderIso.refl` to `OrderIso.refl`. -/
@[simp]
theorem mapPFilter_refl : (OrderIso.refl P).mapPFilter = OrderIso.refl (Order.PFilter P) := by
  ext G p
  simp

/-- `mapPFilter` respects composition of order isomorphisms. -/
@[simp]
theorem mapPFilter_trans (e₁ : P ≃o Q) (e₂ : Q ≃o R) :
    (e₁.trans e₂).mapPFilter = e₁.mapPFilter.trans e₂.mapPFilter := by
  ext G r
  simp [OrderIso.trans_apply]

end OrderIso
