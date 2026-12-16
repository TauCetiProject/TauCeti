/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.Order.Essential

/-!
# Essential submodules

A submodule `N` of `M` is **essential** (also called *large*) when it is indispensable for
separating points of `M`: whenever `N ⊓ K = ⊥` for a submodule `K`, already `K = ⊥`. Essential
submodules are the notion dual to the superfluous submodules of
`TauCeti/Algebra/Module/Submodule/Superfluous.lean`, and a monomorphism `M ↪ Q` is an injective
envelope exactly when `Q` is injective and the image is essential in `Q`.

Mathlib has neither this predicate nor injective envelopes. The predicate is
`TauCeti.IsEssential` from `TauCeti.Order.Essential`, read in the submodule lattice, and its lattice
API lives there: essential submodules are closed upwards and under binary infima, `⊥` is essential
exactly for the zero module (`TauCeti.isEssential_bot_iff` with `Submodule.subsingleton_iff`), and
over an atomic submodule lattice they are exactly the submodules containing every simple submodule
(`TauCeti.isEssential_iff_forall_atom_le`). This file adds the module-theoretic part: the pointwise
criterion and transport along semilinear maps.

The duality with superfluity is not formal — there is no order isomorphism between the submodule
lattices of a module and of a dual object — so the statements are proved, not transported. Two of
them are genuinely less symmetric than their superfluous counterparts: the image of an essential
submodule is essential only along an embedding whose own image is essential
(`TauCeti.IsEssential.map`, the analogue of `TauCeti.IsSuperfluous.comap`), while the preimage is
essential along **any** semilinear map with surjective ring homomorphism
(`TauCeti.IsEssential.comap`, the analogue of `TauCeti.IsSuperfluous.map`).

## Main results

* `TauCeti.isEssential_iff_forall_exists_smul`: a submodule is essential exactly when every nonzero
  element has a nonzero multiple in it.
* `TauCeti.isEssential_comap_subtype_iff` and `TauCeti.isEssential_comap_subtype_sSup`: the same
  criterion for the trace of `N` on a submodule `P`, and the union of a directed family of
  essential extensions of `N` inside `M` is again one.
* `TauCeti.IsEssential.comap`: the preimage of an essential submodule under any semilinear map
  (along a surjective ring homomorphism) is essential.
* `TauCeti.IsEssential.map`: the image of an essential submodule under an embedding whose range is
  itself essential is essential; `TauCeti.isEssential_map_equiv_iff` records that along an
  equivalence this is an equivalence. This is what makes injective envelopes compose.
* `TauCeti.IsEssential.injective_of_injective_comp` and
  `TauCeti.isEssential_range_iff_forall_injective`: an embedding has essential range exactly when
  it is an *essential monomorphism*, that is, when every map out of its target whose composite with
  it is injective is itself injective. This is the minimality that makes an injective envelope an
  injective envelope.
* `TauCeti.isEssential_range_mkQ_comp_subtype`: if `K` is maximal among the submodules disjoint from
  `E`, then `E` has essential image in `M ⧸ K`.
* `LinearMap.exists_injective_and_isEssential_range_mkQ_comp` makes an embedding essential by
  passing to a quotient of its target.

## References

See I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
Algebras, Vol. 1*, Section I.4, and T. Y. Lam, *Lectures on Modules and Rings*, §3.
-/

public section

namespace TauCeti

universe u v w

section Semiring

variable {R : Type u} {R₂ : Type*} {M : Type v} {M₂ : Type w}
  [Semiring R] [Semiring R₂] [AddCommMonoid M] [Module R M] [AddCommMonoid M₂] [Module R₂ M₂]
  {σ : R →+* R₂}

/-- **Essentiality, pointwise.** A submodule is essential exactly when every nonzero element has a
nonzero multiple in it, that is, when it meets every nonzero cyclic submodule. -/
theorem isEssential_iff_forall_exists_smul {N : Submodule R M} :
    IsEssential N ↔ ∀ x : M, x ≠ 0 → ∃ r : R, r • x ∈ N ∧ r • x ≠ 0 := by
  refine ⟨fun hN x hx => ?_, fun H => isEssential_iff.mpr fun K hK => ?_⟩
  · by_contra! h
    refine hx (Submodule.span_singleton_eq_bot.mp
      (hN.eq_bot_of_inf_eq_bot ((Submodule.eq_bot_iff _).mpr ?_)))
    rintro _ ⟨hyN, hy⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact h r hyN
  · refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    by_contra hx0
    obtain ⟨r, hrN, hr0⟩ := H x hx0
    exact hr0 ((Submodule.eq_bot_iff _).mp hK _ ⟨hrN, K.smul_mem r hx⟩)

/-- **Essential extensions inside an ambient module, pointwise.** The trace of `N` on a submodule
`P` is essential in `P` exactly when every nonzero element of `P` has a nonzero multiple in `N`. -/
theorem isEssential_comap_subtype_iff {N P : Submodule R M} :
    IsEssential (N.comap P.subtype) ↔ ∀ x ∈ P, x ≠ 0 → ∃ r : R, r • x ∈ N ∧ r • x ≠ 0 := by
  rw [isEssential_iff_forall_exists_smul]
  refine ⟨fun h x hx hx0 => ?_, fun h x hx0 => ?_⟩
  · obtain ⟨r, hrN, hr0⟩ := h ⟨x, hx⟩ fun h0 => hx0 (congrArg Subtype.val h0)
    exact ⟨r, hrN, fun h0 => hr0 (Subtype.ext h0)⟩
  · obtain ⟨r, hrN, hr0⟩ := h x x.property fun h0 => hx0 (Subtype.ext h0)
    exact ⟨r, hrN, fun h0 => hr0 (congrArg Subtype.val h0)⟩

/-- **Directed unions of essential extensions.** If the trace of `N` is essential in every member
of a directed family of submodules, it is essential in their supremum. This is the chain condition
for Zorn's lemma in the construction of maximal essential extensions. -/
theorem isEssential_comap_subtype_sSup {N : Submodule R M} {c : Set (Submodule R M)}
    (hc : DirectedOn (· ≤ ·) c) (h : ∀ P ∈ c, IsEssential (N.comap P.subtype)) :
    IsEssential (N.comap (sSup c).subtype) := by
  refine isEssential_comap_subtype_iff.mpr fun x hx hx0 => ?_
  rcases c.eq_empty_or_nonempty with rfl | hne
  · exact absurd ((Submodule.mem_bot R).mp (by simpa using hx)) hx0
  obtain ⟨P, hPc, hxP⟩ := (Submodule.mem_sSup_of_directed hne hc).mp hx
  exact isEssential_comap_subtype_iff.mp (h P hPc) x hxP hx0

/-- The preimage of an essential submodule under any semilinear map along a surjective ring
homomorphism is essential. -/
theorem IsEssential.comap [RingHomSurjective σ] {N : Submodule R₂ M₂} (hN : IsEssential N)
    (f : M →ₛₗ[σ] M₂) :
    IsEssential (N.comap f) := by
  refine isEssential_iff.mpr fun K hK => ?_
  rw [Submodule.eq_bot_iff] at hK
  -- The image of `K` meets `N` only in `0`, hence vanishes, ...
  have hmap : K.map f = ⊥ := by
    refine hN.eq_bot_of_inf_eq_bot ((Submodule.eq_bot_iff _).mpr fun y hy => ?_)
    obtain ⟨x, hxK, rfl⟩ := hy.2
    rw [hK x ⟨hy.1, hxK⟩, map_zero]
  -- ... so `K` lies in the kernel, which is contained in the preimage of `N`.
  refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
  have hfx : f x = 0 := (Submodule.eq_bot_iff _).mp hmap (f x) (Submodule.mem_map_of_mem hx)
  exact hK x ⟨Submodule.mem_comap.mpr (by rw [hfx]; exact N.zero_mem), hx⟩

/-- The image of an essential submodule under an embedding whose range is itself essential is
essential. This is what makes injective envelopes compose; unlike the preimage
(`TauCeti.IsEssential.comap`), the image needs both hypotheses on the map: the image of `⊤` under
the inclusion of a non-essential submodule is that submodule, which is not essential. -/
theorem IsEssential.map [RingHomSurjective σ] {N : Submodule R M} (hN : IsEssential N)
    {f : M →ₛₗ[σ] M₂} (hf : Function.Injective f) (hrange : IsEssential (LinearMap.range f)) :
    IsEssential (N.map f) := by
  refine isEssential_iff.mpr fun K hK => ?_
  rw [Submodule.eq_bot_iff] at hK
  -- Upstairs, `N` meets the preimage of `K` only in `0`, so that preimage vanishes, ...
  have hcomap : K.comap f = ⊥ := by
    refine hN.eq_bot_of_inf_eq_bot ((Submodule.eq_bot_iff _).mpr fun x hx => ?_)
    exact hf (by simpa using hK (f x) ⟨Submodule.mem_map_of_mem hx.1, hx.2⟩)
  -- ... hence `K` meets the range of `f` only in `0`, and the range is essential.
  refine hrange.eq_bot_of_inf_eq_bot ((Submodule.eq_bot_iff _).mpr fun y hy => ?_)
  obtain ⟨x, hx⟩ := hy.1
  have hx0 : x = 0 :=
    (Submodule.eq_bot_iff _).mp hcomap x (Submodule.mem_comap.mpr (by rw [hx]; exact hy.2))
  rw [← hx, hx0, map_zero]

/-- Transport along a semilinear equivalence both preserves and reflects essentiality. -/
@[simp]
theorem isEssential_map_equiv_iff {σ' : R₂ →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    {N : Submodule R M} (e : M ≃ₛₗ[σ] M₂) :
    IsEssential (N.map (e : M →ₛₗ[σ] M₂)) ↔ IsEssential N :=
  (Submodule.orderIsoMapComap e).isEssential_iff N

end Semiring

section AddCommGroup

variable {R : Type u} {M : Type v} {M₂ : Type w}
  [Semiring R] [AddCommMonoid M] [Module R M] [AddCommGroup M₂] [Module R M₂]

/-- **An essential range is a minimality condition.** If `f : M →ₗ[R] M₂` has essential range and
`h : M₂ →ₗ[R] M₃` is such that `h ∘ₗ f` is injective, then `h` is already injective. This is what
makes an injective envelope minimal. -/
theorem IsEssential.injective_of_injective_comp {M₃ : Type*} [AddCommMonoid M₃] [Module R M₃]
    {f : M →ₗ[R] M₂} (hf : IsEssential (LinearMap.range f)) {h : M₂ →ₗ[R] M₃}
    (hhf : Function.Injective (h ∘ₗ f)) : Function.Injective h := by
  rw [injective_iff_map_eq_zero, ← LinearMap.ker_eq_bot']
  -- A nonzero element of the kernel would come from a nonzero element killed by `h ∘ₗ f`.
  refine hf.eq_bot_of_inf_eq_bot ((Submodule.eq_bot_iff _).mpr fun y hy => ?_)
  obtain ⟨x, hx⟩ := hy.1
  have hy2 : h y = 0 := hy.2
  have hx0 : x = 0 := hhf (by simp [LinearMap.comp_apply, hx, hy2])
  rw [← hx, hx0, map_zero]

end AddCommGroup

section Ring

variable {R : Type u} {M : Type v} {M₂ : Type w}
  [Ring R] [AddCommMonoid M] [Module R M] [AddCommGroup M₂] [Module R M₂]

/-- **Essential ranges are exactly the essential monomorphisms.** An embedding `f : M →ₗ[R] M₂` has
essential range precisely when no map out of `M₂` can precompose to an embedding without already
being one. It suffices to quantify over targets in the universe of `M₂`; for arbitrary targets the
forward implication is `TauCeti.IsEssential.injective_of_injective_comp`. -/
theorem isEssential_range_iff_forall_injective {f : M →ₗ[R] M₂} (hf : Function.Injective f) :
    IsEssential (LinearMap.range f) ↔
      ∀ {M₃ : Type w} [AddCommMonoid M₃] [Module R M₃] (h : M₂ →ₗ[R] M₃),
        Function.Injective (h ∘ₗ f) → Function.Injective h := by
  constructor
  · intro hrange _ _ _ h hhf
    exact hrange.injective_of_injective_comp hhf
  · refine fun H => isEssential_iff.mpr fun K hK => ?_
    -- The quotient by `K` is the test map: it kills `K` and nothing of the range of `f`.
    have hinj : Function.Injective (K.mkQ ∘ₗ f) := fun a b hab => by
      have hmem : f a - f b ∈ LinearMap.range f ⊓ K :=
        ⟨sub_mem ⟨a, rfl⟩ ⟨b, rfl⟩, (Submodule.Quotient.eq K).mp hab⟩
      rw [hK, Submodule.mem_bot, sub_eq_zero] at hmem
      exact hf hmem
    have hmk := H K.mkQ hinj
    rwa [← LinearMap.ker_eq_bot, Submodule.ker_mkQ] at hmk

/-- **Maximal complements give essential embeddings.** If `K` is maximal among the submodules
disjoint from `E`, then the image of `E` in `M₂ ⧸ K` is essential. (The map `E → M₂ ⧸ K` is
injective already because `E` and `K` are disjoint.) -/
theorem isEssential_range_mkQ_comp_subtype {E K : Submodule R M₂} (hK : Maximal (Disjoint E) K) :
    IsEssential (LinearMap.range (K.mkQ ∘ₗ E.subtype)) := by
  refine isEssential_iff.mpr fun L hL => ?_
  -- The preimage of `L` contains `K` and is still disjoint from `E`, so it is `K` by maximality.
  have hLK : K = L.comap K.mkQ := by
    refine hK.eq_of_le (Submodule.disjoint_def.mpr fun x hxE hxL => ?_) fun x hx => by
      rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr hx]
      exact L.zero_mem
    have hx : K.mkQ x ∈ LinearMap.range (K.mkQ ∘ₗ E.subtype) ⊓ L := ⟨⟨⟨x, hxE⟩, rfl⟩, hxL⟩
    rw [hL, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    exact Submodule.disjoint_def.mp hK.prop x hxE hx
  rw [← Submodule.map_comap_eq_of_surjective K.mkQ_surjective L, ← hLK, Submodule.mkQ_map_self]

/-- Every semilinear embedding over a surjective ring homomorphism becomes an essential
embedding after passing to a suitable quotient of the target. -/
theorem _root_.LinearMap.exists_injective_and_isEssential_range_mkQ_comp
    {S : Type*} [Semiring S] {N : Type*} [AddCommMonoid N] [Module S N]
    {σ : S →+* R} [RingHomSurjective σ] (f : N →ₛₗ[σ] M₂) (hf : Function.Injective f) :
    ∃ K : Submodule R M₂, Function.Injective (K.mkQ ∘ₛₗ f) ∧
      IsEssential (LinearMap.range (K.mkQ ∘ₛₗ f)) := by
  obtain ⟨K, hK⟩ := zorn_le₀ {K : Submodule R M₂ | Disjoint (LinearMap.range f) K}
    (fun c hcS hc ↦
      ⟨sSup c, hc.directedOn.disjoint_sSup_right.mpr fun _ hL ↦ hcS hL, fun _ hz ↦ le_sSup hz⟩)
  refine ⟨K, fun x y hxy ↦ hf ?_, ?_⟩
  · have hd : Disjoint (LinearMap.range f) (LinearMap.ker K.mkQ) := by
      rw [Submodule.ker_mkQ]
      exact hK.prop
    exact (LinearMap.disjoint_ker_iff_injOn.mp hd)
      (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _) hxy
  · have h := isEssential_range_mkQ_comp_subtype hK
    rwa [LinearMap.range_comp, Submodule.range_subtype, ← LinearMap.range_comp] at h

end Ring

end TauCeti
