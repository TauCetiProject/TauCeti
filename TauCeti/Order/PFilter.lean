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

* `Order.PFilter.exists_mem_lowerClosure_iff`, `Order.PFilter.exists_mem_le_of_isLowerSet`:
  meeting downward closures and localizing lower-set intersections below a condition in a filter.
* `Order.PFilter.map`: push a filter forward along a monotone map by taking the upward closure of
  its image.
* `Order.PFilter.comap`: pull a filter back along a monotone map under nonemptiness and
  downward-directedness of the preimage, with round-trip identities `Order.PFilter.map_comap` and
  `Order.PFilter.comap_map`.
* `OrderIso.mapPFilter`: the order isomorphism on `Order.PFilter` induced by an order isomorphism.
-/

@[expose] public section

open Set

universe u v w

namespace Order.PFilter

section Preorder

variable {P : Type u} [Preorder P]

/-- A filter meets a set `A` if and only if it meets the downward closure `lowerClosure A`. -/
theorem exists_mem_lowerClosure_iff (G : PFilter P) (A : Set P) :
    (∃ p ∈ G, p ∈ (lowerClosure A : Set P)) ↔ ∃ q ∈ G, q ∈ A := by
  refine ⟨fun ⟨p, hpG, q, hqA, hpq⟩ ↦ ⟨q, G.mem_of_le hpq hpG, hqA⟩,
    fun ⟨q, hqG, hqA⟩ ↦ ⟨q, hqG, subset_lowerClosure hqA⟩⟩

/-- If a filter `G` meets a lower set `D`, it meets `D` below any condition `p ∈ G`. -/
theorem exists_mem_le_of_isLowerSet (G : PFilter P) {D : Set P} (hD : IsLowerSet D)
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
    (fun _ ⟨_, ⟨p₁, hp₁, rfl⟩, h₁⟩ _ ⟨_, ⟨p₂, hp₂, rfl⟩, h₂⟩ ↦
      let ⟨r, hrG, hr₁, hr₂⟩ := G.directed p₁ hp₁ p₂ hp₂
      ⟨f r, subset_upperClosure (mem_image_of_mem f hrG), (f.monotone hr₁).trans h₁,
        (f.monotone hr₂).trans h₂⟩)
    (fun hle h ↦ (upperClosure _).upper hle h)

/-- The underlying set of `G.map f` is the upward closure of `f '' G`. -/
theorem coe_map (f : P →o Q) (G : PFilter P) :
    (G.map f : Set Q) = upperClosure (f '' (G : Set P)) :=
  rfl

/-- Membership in `G.map f`. -/
@[simp]
theorem mem_map_iff (f : P →o Q) (G : PFilter P) (q : Q) :
    q ∈ G.map f ↔ ∃ p ∈ G, f p ≤ q := by
  rw [← SetLike.mem_coe, coe_map, SetLike.mem_coe, mem_upperClosure]
  simp only [mem_image, exists_exists_and_eq_and, SetLike.mem_coe]

/-- An order embedding reflects membership in the pushed-forward filter `G.map f.toOrderHom`. -/
theorem apply_mem_map_iff (f : P ↪o Q) (G : PFilter P) (p : P) :
    f p ∈ G.map f.toOrderHom ↔ p ∈ G :=
  ⟨fun h ↦ let ⟨_, hrG, hrp⟩ := (mem_map_iff _ _ _).1 h
    G.mem_of_le (f.map_rel_iff.1 hrp) hrG,
    fun hpG ↦ (mem_map_iff _ _ _).2 ⟨p, hpG, le_rfl⟩⟩

/-- Pull a filter back along a monotone map, given that its preimage is nonempty and downward
directed. -/
def comap (f : P →o Q) (H : PFilter Q) (hne : ∃ p, f p ∈ H)
    (hdir : ∀ p₁, f p₁ ∈ H → ∀ p₂, f p₂ ∈ H → ∃ r, f r ∈ H ∧ r ≤ p₁ ∧ r ≤ p₂) :
    PFilter P :=
  IsPFilter.toPFilter <| IsPFilter.of_def
    (F := f ⁻¹' (H : Set Q))
    hne
    (fun p₁ hp₁ p₂ hp₂ ↦ hdir p₁ hp₁ p₂ hp₂)
    (fun hle hp ↦ H.mem_of_le (f.monotone hle) hp)

/-- The underlying set of `H.comap f hne hdir` is the preimage `f ⁻¹' H`. -/
@[simp]
theorem coe_comap (f : P →o Q) (H : PFilter Q) (hne : ∃ p, f p ∈ H)
    (hdir : ∀ p₁, f p₁ ∈ H → ∀ p₂, f p₂ ∈ H → ∃ r, f r ∈ H ∧ r ≤ p₁ ∧ r ≤ p₂) :
    (H.comap f hne hdir : Set P) = f ⁻¹' (H : Set Q) :=
  rfl

/-- Membership in `H.comap f hne hdir`. -/
@[simp]
theorem mem_comap_iff (f : P →o Q) (H : PFilter Q) (hne : ∃ p, f p ∈ H)
    (hdir : ∀ p₁, f p₁ ∈ H → ∀ p₂, f p₂ ∈ H → ∃ r, f r ∈ H ∧ r ≤ p₁ ∧ r ≤ p₂) (p : P) :
    p ∈ H.comap f hne hdir ↔ f p ∈ H :=
  Iff.rfl

/-- Pulling back along `f` and pushing forward along `f` recovers `H` when every member of `H`
lies above some `f p ∈ H`. -/
theorem map_comap (f : P →o Q) (H : PFilter Q) (hne : ∃ p, f p ∈ H)
    (hdir : ∀ p₁, f p₁ ∈ H → ∀ p₂, f p₂ ∈ H → ∃ r, f r ∈ H ∧ r ≤ p₁ ∧ r ≤ p₂)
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
    (hdir : ∀ p₁, f p₁ ∈ G.map f → ∀ p₂, f p₂ ∈ G.map f →
      ∃ r, f r ∈ G.map f ∧ r ≤ p₁ ∧ r ≤ p₂)
    (hpre : ∀ p, f p ∈ G.map f → p ∈ G) :
    (G.map f).comap f hne hdir = G := by
  ext p
  exact ⟨fun hp ↦ hpre p hp, fun hpG ↦ (mem_map_iff _ _ _).2 ⟨p, hpG, le_rfl⟩⟩

end MapComap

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

/-- The underlying set of `e.mapPFilter G` is the image `e '' G`. -/
@[simp]
theorem coe_mapPFilter (e : P ≃o Q) (G : Order.PFilter P) :
    (e.mapPFilter G : Set Q) = e '' (G : Set P) := by
  ext q
  rw [SetLike.mem_coe, show q ∈ e.mapPFilter G ↔ e.symm q ∈ G from mem_map_orderIso e G q]
  exact ⟨fun h ↦ ⟨e.symm q, h, e.apply_symm_apply q⟩,
    fun ⟨p, hpG, hpq⟩ ↦ hpq ▸ (e.symm_apply_apply p).symm ▸ hpG⟩

/-- Membership in `e.mapPFilter G` reduces to membership of `e.symm q` in `G`. -/
@[simp]
theorem mem_mapPFilter_iff (e : P ≃o Q) (G : Order.PFilter P) (q : Q) :
    q ∈ e.mapPFilter G ↔ e.symm q ∈ G :=
  mem_map_orderIso e G q

/-- The inverse of `e.mapPFilter` is `e.symm.mapPFilter`. -/
@[simp]
theorem mapPFilter_symm (e : P ≃o Q) : e.mapPFilter.symm = e.symm.mapPFilter :=
  OrderIso.ext rfl

/-- `mapPFilter` sends `OrderIso.refl` to `OrderIso.refl`. -/
@[simp]
theorem mapPFilter_refl : (OrderIso.refl P).mapPFilter = OrderIso.refl (Order.PFilter P) := by
  ext G p
  simp

/-- `mapPFilter` respects composition of order isomorphisms. -/
theorem mapPFilter_trans (e₁ : P ≃o Q) (e₂ : Q ≃o R) :
    (e₁.trans e₂).mapPFilter = e₁.mapPFilter.trans e₂.mapPFilter := by
  ext G r
  simp [OrderIso.trans_apply]

end OrderIso
