/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Associated
public import TauCeti.GroupTheory.MonoidLocalization.GrothendieckGroup

/-!
# Exact monoid homomorphisms and the exactification of a monoid homomorphism

A homomorphism of commutative monoids `h : M →* N` is *exact* (Kato, §4.6) when an element of the
Grothendieck group `M^gp` lies in `M` as soon as its image under `h^gp : M^gp →* N^gp` lies in `N`.
For integral (cancellative) monoids this says that `M = (h^gp)⁻¹(N)`, i.e. that the square formed
by `h`, `h^gp` and the inclusions `M → M^gp`, `N → N^gp` is cartesian.

For a cancellative target `N`, every `h` factors through an exact homomorphism: its
**exactification** is the submonoid `M' = (h^gp)⁻¹(N)` of `M^gp`, which contains `M`, with the
homomorphism `h' : M' →* N` induced by `h^gp`. This is the monoid underlying the exactification of
log immersions and of `δ_log`-triples (Kato, Proposition 4.10; Koshikawa, Construction 2.17).

* `h'` is exact, and it is a local homomorphism: an element of `M'` is a unit once its image is.
* Two elements of `M'` differ by a unit of `M'` exactly when their images differ by a unit of `N`,
  so `h'` induces an injection `M'/M'^× → N/N^×` of the quotients by units (`Associates`). When
  `h` is surjective, so is `h'`, and this is a bijection `M'/M'^× ≅ N/N^×`.
* The exactification is universal: if `h = k ∘ g` for an exact `k : L →* N` with `L`
  cancellative, then `g` extends uniquely to `M' →* L`, and `k` composed with this extension
  is `h'`.
* `h` is exact exactly when its exactification is the image of `M`.

## Main definitions

* `MonoidHom.IsExact`: exact homomorphisms of commutative monoids.
* `MonoidHom.exactification`: the submonoid `(h^gp)⁻¹(N)` of `M^gp`.
* `MonoidHom.exactificationHom`: the exact homomorphism `h' : (h^gp)⁻¹(N) →* N`.
* `MonoidHom.exactificationLift`: the extension of `g` to `(h^gp)⁻¹(N)` when `h = k ∘ g` with `k`
  exact.

## Main statements

* `MonoidHom.IsExact.comp`: exact homomorphisms compose.
* `MulEquiv.isExact`: isomorphisms are exact.
* `MonoidHom.exactification_eq_mrange_iff`: `h` is exact iff its exactification is `M`.
* `MonoidHom.isExact_exactificationHom`: the exactification is exact.
* `MonoidHom.associated_exactificationHom_iff`: `h'` reflects association.
* `MonoidHom.associatesMap_exactificationHom_bijective`: for surjective `h`,
  `M'/M'^× ≅ N/N^×`.
* `MonoidHom.comp_exactificationLift` and `MonoidHom.eq_exactificationLift`: the universal
  property.

## References

* K. Kato, *Logarithmic structures of Fontaine–Illusie*, §4.6 and Proposition 4.10.
* T. Koshikawa, *Logarithmic prismatic cohomology I*, §2, Construction 2.17.
-/

public section

open Algebra

namespace MonoidHom

variable {M N L : Type*} [CommMonoid M] [CommMonoid N] [CommMonoid L]

/-- A homomorphism of commutative monoids `h : M →* N` is **exact** (Kato, §4.6) when every element
of the Grothendieck group `M^gp` whose image under `h^gp` lies in (the image of) `N` lies in (the
image of) `M`. For cancellative monoids this says `M = (h^gp)⁻¹(N)`. -/
def IsExact (h : M →* N) : Prop :=
  ∀ x : GrothendieckGroup M,
    GrothendieckGroup.map h x ∈ MonoidHom.mrange (GrothendieckGroup.of (M := N)) →
      x ∈ MonoidHom.mrange (GrothendieckGroup.of (M := M))

theorem isExact_iff (h : M →* N) :
    h.IsExact ↔ ∀ x : GrothendieckGroup M,
      GrothendieckGroup.map h x ∈ MonoidHom.mrange (GrothendieckGroup.of (M := N)) →
        x ∈ MonoidHom.mrange (GrothendieckGroup.of (M := M)) :=
  Iff.rfl

/-- The identity is exact. -/
theorem isExact_id : (MonoidHom.id M).IsExact := fun x hx => by
  rwa [GrothendieckGroup.map_id, MonoidHom.id_apply] at hx

/-- Exact homomorphisms compose. -/
theorem IsExact.comp {k : L →* N} {g : M →* L} (hk : k.IsExact) (hg : g.IsExact) :
    (k.comp g).IsExact := fun x hx =>
  hg x (hk _ (by rwa [GrothendieckGroup.map_map]))

/-- An isomorphism of commutative monoids is exact. -/
theorem _root_.MulEquiv.isExact (e : M ≃* N) : (e : M →* N).IsExact := fun x ⟨n, hn⟩ => by
  refine ⟨(e.symm : N →* M) n, ?_⟩
  have h := GrothendieckGroup.map_map (e.symm : N →* M) (e : M →* N) x
  rwa [← hn, GrothendieckGroup.map_of, MulEquiv.toMonoidHom_symm_comp_toMonoidHom,
    GrothendieckGroup.map_id, MonoidHom.id_apply] at h

/-! ### The exactification -/

/-- The **exactification** of `h : M →* N`: the submonoid `(h^gp)⁻¹(N)` of the Grothendieck group
`M^gp`, of the elements whose image under `h^gp` lies in (the image of) `N` (Kato,
Proposition 4.10). It contains `M` (`MonoidHom.of_mem_exactification`). -/
noncomputable def exactification (h : M →* N) : Submonoid (GrothendieckGroup M) :=
  (MonoidHom.mrange (GrothendieckGroup.of (M := N))).comap (GrothendieckGroup.map h)

@[simp]
theorem mem_exactification_iff {h : M →* N} {x : GrothendieckGroup M} :
    x ∈ h.exactification ↔ ∃ n, GrothendieckGroup.of n = GrothendieckGroup.map h x :=
  Iff.rfl

/-- The exactification of `h : M →* N` contains `M`. -/
theorem of_mem_exactification (h : M →* N) (m : M) : GrothendieckGroup.of m ∈ h.exactification :=
  ⟨h m, (GrothendieckGroup.map_of h m).symm⟩

theorem mrange_of_le_exactification (h : M →* N) :
    MonoidHom.mrange (GrothendieckGroup.of (M := M)) ≤ h.exactification := by
  rintro _ ⟨m, rfl⟩
  exact h.of_mem_exactification m

/-- A homomorphism is exact exactly when its exactification is (the image of) `M`. -/
theorem exactification_eq_mrange_iff (h : M →* N) :
    h.exactification = MonoidHom.mrange (GrothendieckGroup.of (M := M)) ↔ h.IsExact :=
  ⟨fun he _ hx => he ▸ hx, fun he => le_antisymm (fun x hx => he x hx)
    h.mrange_of_le_exactification⟩

/-- The exactification of a composite `k ∘ g` with `k` exact is that of `g`. -/
theorem IsExact.exactification_comp {k : L →* N} (hk : k.IsExact) (g : M →* L) :
    (k.comp g).exactification = g.exactification := by
  ext x
  constructor
  · intro hx
    obtain ⟨l, hl⟩ := hk (GrothendieckGroup.map g x) (by rwa [GrothendieckGroup.map_map])
    exact ⟨l, hl⟩
  · rintro ⟨l, hl⟩
    exact ⟨k l, by rw [GrothendieckGroup.map_comp, MonoidHom.comp_apply, ← hl,
      GrothendieckGroup.map_of]⟩

section Hom

variable [IsCancelMul N]

/-- The homomorphism `h' : (h^gp)⁻¹(N) →* N` from the exactification of `h : M →* N`, induced by
`h^gp`, for a cancellative `N`. It extends `h` (`MonoidHom.exactificationHom_of`) and is exact
(`MonoidHom.isExact_exactificationHom`). -/
noncomputable def exactificationHom (h : M →* N) : h.exactification →* N where
  toFun x := (mem_exactification_iff.1 x.property).choose
  map_one' := GrothendieckGroup.of_injective <| by
    rw [(mem_exactification_iff.1 (1 : h.exactification).property).choose_spec,
      OneMemClass.coe_one, map_one, map_one]
  map_mul' x y := GrothendieckGroup.of_injective <| by
    rw [(mem_exactification_iff.1 (x * y).property).choose_spec, map_mul,
      (mem_exactification_iff.1 x.property).choose_spec,
      (mem_exactification_iff.1 y.property).choose_spec, Submonoid.coe_mul, map_mul]

/-- `h'` is induced by `h^gp`. -/
theorem of_exactificationHom (h : M →* N) (x : h.exactification) :
    GrothendieckGroup.of (h.exactificationHom x) = GrothendieckGroup.map h x :=
  (mem_exactification_iff.1 x.property).choose_spec

/-- `h'` extends `h`. -/
theorem exactificationHom_of (h : M →* N) (m : M) :
    h.exactificationHom ⟨GrothendieckGroup.of m, h.of_mem_exactification m⟩ = h m :=
  GrothendieckGroup.of_injective (by rw [of_exactificationHom, GrothendieckGroup.map_of])

theorem exactificationHom_comp_codRestrict (h : M →* N) :
    h.exactificationHom.comp (GrothendieckGroup.of.codRestrict _ h.of_mem_exactification) = h :=
  MonoidHom.ext h.exactificationHom_of

/-- An element of the exactification whose image under `h'` is a unit is a unit. -/
instance isLocalHom_exactificationHom (h : M →* N) : IsLocalHom h.exactificationHom where
  map_nonunit x hx := by
    obtain ⟨u, hu⟩ := hx
    have hmem : (x : GrothendieckGroup M)⁻¹ ∈ h.exactification :=
      ⟨(u⁻¹ : Nˣ), by
        rw [map_inv, ← h.of_exactificationHom, ← hu]
        exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])⟩
    exact ⟨⟨x, ⟨_, hmem⟩, Subtype.ext (mul_inv_cancel _), Subtype.ext (inv_mul_cancel _)⟩, rfl⟩

/-- Two elements of the exactification are associated (differ by a unit) exactly when their images
under `h'` are. -/
theorem associated_exactificationHom_iff (h : M →* N) {x y : h.exactification} :
    Associated (h.exactificationHom x) (h.exactificationHom y) ↔ Associated x y := by
  refine ⟨fun ⟨v, hv⟩ => ?_, fun hxy => hxy.map h.exactificationHom⟩
  -- If `h' a * w = h' b` for a unit `w` of `N`, then `h^gp (b / a) = w`, so `b / a ∈ M'`.
  have hmem (a b : h.exactification) (w : Nˣ)
      (hw : h.exactificationHom a * w = h.exactificationHom b) :
      (b : GrothendieckGroup M) / a ∈ h.exactification :=
    ⟨w, by rw [map_div, ← h.of_exactificationHom, ← h.of_exactificationHom, ← hw, map_mul,
      mul_div_cancel_left]⟩
  have hv' : h.exactificationHom y * ↑v⁻¹ = h.exactificationHom x := by
    rw [← hv, Units.mul_inv_cancel_right]
  refine ⟨⟨⟨_, hmem x y v hv⟩, ⟨_, hmem y x v⁻¹ hv'⟩, ?_, ?_⟩, Subtype.ext ?_⟩ <;>
    simp [div_mul_div_cancel, div_self', mul_div_cancel]

/-- The exactification `h' : M' →* N` of `h` is exact. -/
theorem isExact_exactificationHom (h : M →* N) : h.exactificationHom.IsExact := by
  intro x ⟨n, hn⟩
  obtain ⟨a, b, hab⟩ := GrothendieckGroup.exists_mul_of_eq_of x
  -- The fraction `a / b` of `M^gp` lies in `M'`, and represents `x`.
  have hc : (a : GrothendieckGroup M) / b ∈ h.exactification := by
    refine ⟨n, ?_⟩
    rw [map_div, ← h.of_exactificationHom a, ← h.of_exactificationHom b, eq_div_iff_mul_eq', hn,
      ← GrothendieckGroup.map_of h.exactificationHom b, ← map_mul, hab,
      GrothendieckGroup.map_of]
  refine ⟨⟨_, hc⟩, mul_right_cancel (b := GrothendieckGroup.of b) ?_⟩
  rw [hab, ← map_mul]
  exact congrArg _ (Subtype.ext (div_mul_cancel _ _))

/-- If `h` is surjective, so is its exactification `h'`. -/
theorem exactificationHom_surjective {h : M →* N} (hh : Function.Surjective h) :
    Function.Surjective h.exactificationHom := fun n => by
  obtain ⟨m, rfl⟩ := hh n
  exact ⟨_, h.exactificationHom_of m⟩

/-- The exactification `h' : M' →* N` induces an injection `M'/M'^× → N/N^×` of the quotients by
the units. -/
theorem associatesMap_exactificationHom_injective (h : M →* N) :
    Function.Injective (Associates.map h.exactificationHom) := fun a b hab => by
  obtain ⟨x, rfl⟩ := Associates.mk_surjective a
  obtain ⟨y, rfl⟩ := Associates.mk_surjective b
  rw [Associates.map_mk, Associates.map_mk, Associates.mk_eq_mk_iff_associated] at hab
  exact Associates.mk_eq_mk_iff_associated.2 (h.associated_exactificationHom_iff.1 hab)

/-- For a surjective `h`, the exactification `h' : M' →* N` induces a bijection
`M'/M'^× ≅ N/N^×` of the quotients by the units (Koshikawa, Construction 2.17). -/
theorem associatesMap_exactificationHom_bijective {h : M →* N} (hh : Function.Surjective h) :
    Function.Bijective (Associates.map h.exactificationHom) := by
  refine ⟨h.associatesMap_exactificationHom_injective, fun a => ?_⟩
  obtain ⟨n, rfl⟩ := Associates.mk_surjective a
  obtain ⟨x, rfl⟩ := exactificationHom_surjective hh n
  exact ⟨Associates.mk x, Associates.map_mk _ _⟩

end Hom

/-! ### The universal property of the exactification -/

section Lift

variable [IsCancelMul L] {k : L →* N} (hk : k.IsExact) {g : M →* L} {h : M →* N}
  (hkg : k.comp g = h)

/-- The extension `M' →* L` of `g : M →* L` to the exactification `M'` of `h = k ∘ g`, for an
exact `k : L →* N` and a cancellative `L`, induced by `g^gp`. -/
noncomputable def exactificationLift : h.exactification →* L :=
  g.exactificationHom.comp (Submonoid.inclusion (hkg ▸ (hk.exactification_comp g).le))

/-- The extension of `g` to the exactification is induced by `g^gp`. -/
theorem of_exactificationLift (x : h.exactification) :
    GrothendieckGroup.of (exactificationLift hk hkg x) = GrothendieckGroup.map g x :=
  g.of_exactificationHom _

/-- The extension of `g` to the exactification extends `g`. -/
theorem exactificationLift_of (m : M) :
    exactificationLift hk hkg ⟨GrothendieckGroup.of m, h.of_mem_exactification m⟩ = g m :=
  GrothendieckGroup.of_injective (by rw [of_exactificationLift, GrothendieckGroup.map_of])

theorem exactificationLift_comp_codRestrict :
    (exactificationLift hk hkg).comp
      (GrothendieckGroup.of.codRestrict _ h.of_mem_exactification) = g :=
  MonoidHom.ext (exactificationLift_of hk hkg)

variable [IsCancelMul N]

/-- Composing the extension `M' →* L` of `g` with `k` gives the exactification `h' : M' →* N`. -/
@[simp]
theorem comp_exactificationLift : k.comp (exactificationLift hk hkg) = h.exactificationHom :=
  MonoidHom.ext fun x => GrothendieckGroup.of_injective <| by
    rw [comp_apply, ← GrothendieckGroup.map_of, of_exactificationLift, GrothendieckGroup.map_map,
      hkg, of_exactificationHom]

omit [IsCancelMul N] in
/-- Uniqueness of the extension: a homomorphism `M' →* L` restricting to `g` on `M` is
`exactificationLift hk hkg`. -/
theorem eq_exactificationLift (g' : h.exactification →* L)
    (hg' : g'.comp (GrothendieckGroup.of.codRestrict _ h.of_mem_exactification) = g) :
    g' = exactificationLift hk hkg :=
  GrothendieckGroup.submonoid_hom_ext h.of_mem_exactification fun m => by
    rw [exactificationLift_of, ← hg', comp_apply, codRestrict_apply]

end Lift

end MonoidHom
