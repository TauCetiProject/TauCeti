/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Directed
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.LinearAlgebra.Quotient.Subquotient

import Mathlib.Order.OrderIsoNat
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

/-!
# Graded pieces and strict maps of filtered modules

Let `F : ℤ → Submodule R M` and `G : ℤ → Submodule R N` be increasing filtrations by submodules.
This file records two basic notions of the theory of filtered modules, in the conventions of
Deligne and Saito.

* `TauCeti.GradedPiece F p` is the graded piece `gr^F_p M = F_p M / F_{p-1} M`, the subquotient
  `Submodule.Subquotient (F p) (F (p - 1))`. The map `Submodule.Subquotient.map u h h'`
  sends this graded piece to `gr^G_q N` when `u` sends `F_p M` into `G_q N` and `F_{p-1} M`
  into `G_{q-1} N`. For a filtered linear map `u`, `TauCeti.GradedPiece.map u hu p` gives
  the map `gr^F_p M → gr^G_p N` at each index `p`, and a linear equivalence carrying `F` to `G`
  gives the equivalences `TauCeti.GradedPiece.congr`. In a module of finite length only finitely
  many graded pieces are nonzero (`TauCeti.finite_setOf_nontrivial_gradedPiece`), and if `F a = 0`
  and `F b = M`, those outside the degrees `a < p ≤ b` vanish
  (`TauCeti.subsingleton_gradedPiece_of_notMem_Ioc`).
* `LinearMap.IsStrict u F G` says that a linear map `u : M → N` is *strict*:
  `u (F_p M) = u M ∩ G_p N` for every `p`. This is the image condition of Deligne
  (*Théorie de Hodge II*, §1.1.5) and Saito (*Modules de Hodge polarisables*, §1.1), used in
  Tau Ceti for mixed Hodge structures in
  `TauCeti.Hodge.MixedHodgeStructure.Hom.range_inf_F_eq_map_F`.
  It differs from Mathlib's `CategoryTheory.FilteredObject.IsStrictHom`, which asks for
  `F_p M = u⁻¹ (G_p N)`; that condition implies this one, but the zero map `M → 0` is strict
  in the present sense for every filtration of `M`, and satisfies the preimage condition only
  when every `F_p M` is all of `M`.

A strict surjection carries the filtration of its source onto that of its target
(`LinearMap.IsStrict.map_eq_of_surjective`), and a strict injection induces the filtration of its
source from that of its target (`LinearMap.IsStrict.comap_eq_of_injective`).

The main result, `LinearMap.isStrict_iff_forall_map_add_one_inf_le`, reduces strictness of a
filtered map, for an exhaustive source filtration, to the one-step condition
`u (F_{p+1} M) ∩ G_p N ⊆ u (F_p M)`. This is the form in which strictness is detected by the
Rees module in `TauCeti.Algebra.Module.Filtration.Rees`.
-/

public section

namespace TauCeti

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The graded piece `gr^F_p M = F_p M / F_{p-1} M` of an increasing filtration by
submodules, the subquotient of `F_p M` by `F_{p-1} M`. Whether a class vanishes, or two classes
agree, is read off with `Submodule.Subquotient.mk_eq_zero_iff` and
`Submodule.Subquotient.mk_eq_mk_iff`, and whether the graded piece is zero with
`Submodule.Subquotient.subsingleton_iff`. -/
abbrev GradedPiece (F : ℤ → Submodule R M) (p : ℤ) : Type _ :=
  (F p).Subquotient (F (p - 1))

variable {N : Type*} [AddCommGroup N] [Module R N] {F : ℤ → Submodule R M}
  {G : ℤ → Submodule R N}

/-- The map `gr^F_p M → gr^G_p N` induced on graded pieces by a linear map `u` sending each
`F_p M` into `G_p N`. -/
noncomputable def GradedPiece.map (u : M →ₗ[R] N) (hu : ∀ p, F p ≤ (G p).comap u) (p : ℤ) :
    GradedPiece F p →ₗ[R] GradedPiece G p :=
  Submodule.Subquotient.map u (hu p) (hu (p - 1))

/-- The induced map on graded pieces sends the class of an element to the class of its image. -/
@[simp]
theorem GradedPiece.map_mk (u : M →ₗ[R] N) (hu : ∀ p, F p ≤ (G p).comap u) (p : ℤ) (x : F p) :
    GradedPiece.map u hu p (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨u x, hu p x.property⟩ :=
  Submodule.Subquotient.map_mk u (hu p) (hu (p - 1)) x

/-- The identity induces the identity on graded pieces. -/
@[simp]
theorem GradedPiece.map_id (hu : ∀ p, F p ≤ (F p).comap LinearMap.id := fun _ ↦ le_rfl)
    (p : ℤ) : GradedPiece.map LinearMap.id hu p = LinearMap.id :=
  Submodule.Subquotient.map_id (F p) (F (p - 1))

/-- The zero map induces the zero map on graded pieces. -/
@[simp]
theorem GradedPiece.map_zero (hz : ∀ p, F p ≤ (G p).comap (0 : M →ₗ[R] N) := fun _ ↦ by simp)
    (p : ℤ) : GradedPiece.map (0 : M →ₗ[R] N) hz p = 0 :=
  Submodule.Subquotient.map_zero (F p) (F (p - 1)) (G p) (G (p - 1))

/-- The map induced on graded pieces by a composite is the composite of the induced maps. -/
theorem GradedPiece.map_comp {O : Type*} [AddCommGroup O] [Module R O] {H : ℤ → Submodule R O}
    (f : M →ₗ[R] N) (hf : ∀ p, F p ≤ (G p).comap f) (g : N →ₗ[R] O)
    (hg : ∀ p, G p ≤ (H p).comap g)
    (hgf : ∀ p, F p ≤ (H p).comap (g ∘ₗ f) := fun p ↦ (hf p).trans (Submodule.comap_mono (hg p)))
    (p : ℤ) :
    GradedPiece.map (g ∘ₗ f) hgf p = GradedPiece.map g hg p ∘ₗ GradedPiece.map f hf p :=
  Submodule.Subquotient.map_comp f (hf p) (hf (p - 1)) g (hg p) (hg (p - 1))

/-- A linear equivalence carrying a filtration `F` to a filtration `G` induces linear equivalences
of the graded pieces. -/
noncomputable def GradedPiece.congr (e : M ≃ₗ[R] N) (he : ∀ p, (F p).map (e : M →ₗ[R] N) = G p)
    (p : ℤ) : GradedPiece F p ≃ₗ[R] GradedPiece G p :=
  (LinearMap.mapSubquotientEquivOfInjective (e : M →ₗ[R] N) e.injective _ _).symm.trans
    (Submodule.subquotientEquivOfEq _ _ _ _ (he (p - 1)) (he p))

/-- The equivalence of graded pieces induced by `e` sends the class of `x` to the class of
`e x`. -/
@[simp]
theorem GradedPiece.congr_mk (e : M ≃ₗ[R] N) (he : ∀ p, (F p).map (e : M →ₗ[R] N) = G p) (p : ℤ)
    (x : F p) : GradedPiece.congr e he p (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨e x, he p ▸ Submodule.mem_map_of_mem x.property⟩ := by
  rw [GradedPiece.congr, LinearEquiv.trans_apply,
    LinearMap.mapSubquotientEquivOfInjective_symm_apply, Submodule.subquotientEquivOfEq_mk]
  exact congrArg _ (Subtype.ext (Submodule.coe_equivMapOfInjective_apply _ e.injective _ x))

/-- As a linear map, the equivalence of graded pieces induced by `e` is the induced map
`GradedPiece.map e`. -/
@[simp]
theorem GradedPiece.coe_congr (e : M ≃ₗ[R] N) (he : ∀ p, (F p).map (e : M →ₗ[R] N) = G p) (p : ℤ) :
    (GradedPiece.congr e he p : GradedPiece F p →ₗ[R] GradedPiece G p) =
      GradedPiece.map (e : M →ₗ[R] N) (fun p ↦ Submodule.map_le_iff_le_comap.1 (he p).le) p :=
  Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by simp

/-- The identity induces the identity equivalence on graded pieces. -/
@[simp]
theorem GradedPiece.congr_refl
    (he : ∀ p, (F p).map (LinearEquiv.refl R M : M →ₗ[R] M) = F p := fun _ ↦ Submodule.map_id _)
    (p : ℤ) : GradedPiece.congr (.refl R M) he p = .refl R (GradedPiece F p) :=
  LinearEquiv.toLinearMap_injective <| by simp

/-- The inverse of the equivalence of graded pieces induced by `e` is induced by `e.symm`. -/
@[simp]
theorem GradedPiece.congr_symm (e : M ≃ₗ[R] N) (he : ∀ p, (F p).map (e : M →ₗ[R] N) = G p)
    (p : ℤ) : (GradedPiece.congr e he p).symm =
      GradedPiece.congr e.symm (fun p ↦ (Submodule.map_symm_eq_iff e).2 (he p)) p := by
  refine LinearEquiv.ext fun z ↦ (LinearEquiv.symm_apply_eq _).2 ?_
  induction z using Submodule.Quotient.induction_on with | _ x
  simp

/-- The equivalence of graded pieces induced by a composite is the composite of the induced
equivalences. -/
theorem GradedPiece.congr_trans {O : Type*} [AddCommGroup O] [Module R O] {H : ℤ → Submodule R O}
    (e : M ≃ₗ[R] N) (he : ∀ p, (F p).map (e : M →ₗ[R] N) = G p) (e' : N ≃ₗ[R] O)
    (he' : ∀ p, (G p).map (e' : N →ₗ[R] O) = H p)
    (hee' : ∀ p, (F p).map (e.trans e' : M →ₗ[R] O) = H p := fun p ↦ by
      rw [LinearEquiv.coe_trans, Submodule.map_comp, he, he']) (p : ℤ) :
    GradedPiece.congr (e.trans e') hee' p =
      (GradedPiece.congr e he p).trans (GradedPiece.congr e' he' p) := by
  ext z
  induction z using Submodule.Quotient.induction_on with | _ x
  simp

/-- The equivalence of graded pieces induced by `e` conjugates the map induced by an endomorphism
`u` into the map induced by the conjugate of `u` by `e`. -/
theorem GradedPiece.congr_conj_map {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {F : ℤ → Submodule R M} {G : ℤ → Submodule R N} (e : M ≃ₗ[R] N)
    (he : ∀ p, (F p).map (e : M →ₗ[R] N) = G p) {u : M →ₗ[R] M} (hu : ∀ p, F p ≤ (F p).comap u)
    (hu' : ∀ p, G p ≤ (G p).comap (e.conj u)) (p : ℤ) :
    (GradedPiece.congr e he p).conj (GradedPiece.map u hu p) =
      GradedPiece.map (e.conj u) hu' p := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨z, rfl⟩ := (GradedPiece.congr e he p).surjective z
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  induction z using Submodule.Quotient.induction_on with | _ x
  simp [LinearEquiv.conj_apply_apply]

/-- Filtered linear maps with composite zero induce maps of the graded pieces with composite
zero. -/
theorem GradedPiece.map_comp_eq_zero {O : Type*} [AddCommGroup O] [Module R O]
    {H : ℤ → Submodule R O} {f : M →ₗ[R] N} {g : N →ₗ[R] O} (hf : ∀ p, F p ≤ (G p).comap f)
    (hg : ∀ p, G p ≤ (H p).comap g) (h : g ∘ₗ f = 0) (p : ℤ) :
    GradedPiece.map g hg p ∘ₗ GradedPiece.map f hf p = 0 := by
  rw [← GradedPiece.map_comp f hf g hg]
  simp only [h, GradedPiece.map_zero]

/-- The map induced on graded pieces by a power of a filtered endomorphism is the power of the
induced map. -/
theorem GradedPiece.map_pow {u : M →ₗ[R] M} (hu : ∀ p, F p ≤ (F p).comap u) (n : ℕ)
    (hun : ∀ p, F p ≤ (F p).comap (u ^ n) := fun p ↦ (F p).le_comap_pow_of_le_comap (hu p) n)
    (p : ℤ) : GradedPiece.map (u ^ n) hun p = GradedPiece.map u hu p ^ n := by
  induction n with
  | zero => simp only [pow_zero, Module.End.one_eq_id, GradedPiece.map_id]
  | succ n ih =>
    simp only [pow_succ, Module.End.mul_eq_comp]
    rw [GradedPiece.map_comp u hu _ fun p ↦ (F p).le_comap_pow_of_le_comap (hu p) n, ih]

/-- A nilpotent filtered endomorphism induces nilpotent endomorphisms of the graded pieces. -/
theorem GradedPiece.isNilpotent_map {u : M →ₗ[R] M} (h : IsNilpotent u)
    (hu : ∀ p, F p ≤ (F p).comap u) (p : ℤ) : IsNilpotent (GradedPiece.map u hu p) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  rw [← GradedPiece.map_pow hu n]
  simp only [hn, GradedPiece.map_zero]

/-- Two filtered linear maps induce the same map on the graded piece `gr^F_p M` when their
difference sends `F_p M` into `G_{p-1} N`. -/
theorem GradedPiece.map_eq_of_sub_mem {u v : M →ₗ[R] N} (hu : ∀ p, F p ≤ (G p).comap u)
    (hv : ∀ p, F p ≤ (G p).comap v) {p : ℤ} (h : ∀ x ∈ F p, u x - v x ∈ G (p - 1)) :
    GradedPiece.map u hu p = GradedPiece.map v hv p := by
  refine LinearMap.ext fun z ↦ ?_
  induction z using Submodule.Quotient.induction_on with | _ x
  rw [GradedPiece.map_mk, GradedPiece.map_mk, Submodule.Subquotient.mk_eq_mk_iff]
  exact h x x.property

/-- A filtered endomorphism squaring to zero induces endomorphisms of the graded pieces squaring
to zero. -/
theorem GradedPiece.map_comp_self_eq_zero {u : M →ₗ[R] M} (hu : ∀ p, F p ≤ (F p).comap u)
    (h : u ∘ₗ u = 0) (p : ℤ) : GradedPiece.map u hu p ∘ₗ GradedPiece.map u hu p = 0 :=
  GradedPiece.map_comp_eq_zero hu hu h p

/-- An increasing `ℤ`-indexed filtration of a module of finite length has only finitely many nonzero
graded pieces. -/
theorem finite_setOf_nontrivial_gradedPiece [IsNoetherian R M] [IsArtinian R M] (hF : Monotone F) :
    {p | Nontrivial (GradedPiece F p)}.Finite := by
  -- `F` is strictly increasing on this set, whose order is therefore well-founded both ways.
  have hmono : StrictMonoOn F {p | Nontrivial (GradedPiece F p)} := fun p _ r hr hpr ↦ by
    refine (hF (Int.le_sub_one_of_lt hpr)).trans_lt (lt_of_le_not_ge (hF (by omega)) fun h ↦ ?_)
    exact not_subsingleton_iff_nontrivial.2 hr (Submodule.Subquotient.subsingleton_iff.2 h)
  have := hmono.strictMono.wellFoundedLT
  have := hmono.strictMono.wellFoundedGT
  exact Finite.of_wellFoundedLT_of_wellFoundedGT _

/-- For an increasing `ℤ`-indexed filtration running from `F a = 0` to `F b = M`, the graded pieces
outside the degrees `a < p ≤ b` are zero. -/
theorem subsingleton_gradedPiece_of_notMem_Ioc (hF : Monotone F) {a b p : ℤ} (ha : F a = ⊥)
    (hb : F b = ⊤) (hp : p ∉ Finset.Ioc a b) : Subsingleton (GradedPiece F p) := by
  rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hp
  rw [Submodule.Subquotient.subsingleton_iff]
  rcases hp with hp | hp
  · exact (hF hp).trans (ha.trans_le bot_le)
  · exact le_top.trans (hb.ge.trans (hF (by omega)))

end TauCeti

namespace LinearMap

variable {R M N ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- A linear map `u : M → N` is *strict* for filtrations `F` of `M` and `G` of `N` when
`u (F_p M) = u M ∩ G_p N` for every index `p`. In particular a strict map sends `F_p M`
into `G_p N`. -/
def IsStrict (u : M →ₗ[R] N) (F : ι → Submodule R M) (G : ι → Submodule R N) : Prop :=
  ∀ p, (F p).map u = range u ⊓ G p

variable {u : M →ₗ[R] N} {F : ι → Submodule R M} {G : ι → Submodule R N}

theorem isStrict_iff : u.IsStrict F G ↔ ∀ p, (F p).map u = range u ⊓ G p := Iff.rfl

/-- A strict map is filtered. -/
theorem IsStrict.le_comap (h : u.IsStrict F G) (p : ι) : F p ≤ (G p).comap u :=
  Submodule.map_le_iff_le_comap.mp ((h p).le.trans inf_le_right)

/-- A filtered map is strict exactly when every element of `G_p N` in its range is the image of
an element of `F_p M`. -/
theorem isStrict_iff_range_inf_le (hu : ∀ p, F p ≤ (G p).comap u) :
    u.IsStrict F G ↔ ∀ p, range u ⊓ G p ≤ (F p).map u := by
  refine ⟨fun h p ↦ (h p).ge, fun h p ↦ le_antisymm ?_ (h p)⟩
  exact le_inf (LinearMap.map_le_range) (Submodule.map_le_iff_le_comap.mpr (hu p))

/-- A strict surjective map sends each step of the source filtration onto the corresponding step of
the target filtration. -/
theorem IsStrict.map_eq_of_surjective (h : u.IsStrict F G) (hu : Function.Surjective u) (p : ι) :
    (F p).map u = G p := by
  rw [h p, range_eq_top.mpr hu, top_inf_eq]

/-- For a strict injective map, each step of the source filtration is the preimage of the
corresponding step of the target filtration. -/
theorem IsStrict.comap_eq_of_injective (h : u.IsStrict F G) (hu : Function.Injective u) (p : ι) :
    (G p).comap u = F p :=
  Submodule.map_injective_of_injective hu ((Submodule.map_comap_eq u (G p)).trans (h p).symm)

/-- The identity is strict for a filtration and itself. -/
@[simp]
theorem isStrict_id : (LinearMap.id : M →ₗ[R] M).IsStrict F F := fun p ↦ by
  simp

/-- For `ℤ`-indexed filtrations with `F` exhaustive, strictness of a filtered map `u` can be
checked one step at a time: `u` is strict exactly when every element of `G_p N` that is the image
of an element of `F_{p+1} M` is already the image of an element of `F_p M`. -/
theorem isStrict_iff_forall_map_add_one_inf_le {F : ℤ → Submodule R M} {G : ℤ → Submodule R N}
    (hF : Monotone F) (hG : Monotone G) (hu : ∀ p, F p ≤ (G p).comap u)
    (hex : ⨆ p, F p = ⊤) :
    u.IsStrict F G ↔ ∀ p, (F (p + 1)).map u ⊓ G p ≤ (F p).map u := by
  refine ⟨fun h p ↦ (inf_le_inf_right _ LinearMap.map_le_range).trans (h p).ge, fun h ↦ ?_⟩
  -- Descend from a step containing a preimage to the step `p`, one index at a time.
  have hdesc : ∀ (p : ℤ) (k : ℕ), (F (p + k)).map u ⊓ G p ≤ (F p).map u := by
    intro p k
    induction k with
    | zero => simp
    | succ k ih =>
      refine fun n hn ↦ ih ⟨?_, hn.2⟩
      have hle : G p ≤ G (p + k) := hG (by omega)
      simpa [add_assoc] using h (p + k) ⟨by simpa [add_assoc] using hn.1, hle hn.2⟩
  refine (isStrict_iff_range_inf_le hu).mpr fun p n ⟨⟨m, hm⟩, hn⟩ ↦ ?_
  have hmem : m ∈ ⨆ q, F q := hex ▸ Submodule.mem_top
  obtain ⟨q, hq⟩ := (Submodule.mem_iSup_of_directed F hF.directed_le).mp hmem
  refine hdesc p (q - p).toNat ⟨⟨m, hF (by omega) hq, hm⟩, hn⟩

end LinearMap
