/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.Basic
public import TauCeti.RingTheory.Finiteness.Cofinite
import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
import Mathlib.Algebra.Module.LinearMap.FiniteRange
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Vectors finite under the enveloping centre

A vector of a Lie module is finite under the centre of the universal enveloping
algebra if some ideal of the centre of finite codimension annihilates it.
Equivalently, its orbit under the centre spans a finitely generated submodule
over the base ring. Negation preserves this condition over every base ring.
Over a Noetherian ring it is also stable under sums and differences and defines a Lie submodule, and
a single ideal kills finitely many such vectors.

For automorphic forms this is a condition on one function at a time. The ideal
may depend on the function. The result on intertwining the centre allows the
action on the centre itself to be nontrivial, as can happen for translations
by elements outside the identity component.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations* (1979),
  §§1.3(c) and 4.2(c), for the ideal of finite codimension annihilating a form.
-/

public section

namespace TauCeti.UniversalEnvelopingAlgebra

variable {R L M N : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

local notation "Z" => Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R L)

variable (R L) in
/-- Some ideal of the enveloping centre with quotient finite over `R` kills `m`. -/
def IsCenterFinite (m : M) : Prop :=
  ∃ I : Ideal Z, Module.Finite R (Z ⧸ I) ∧ ∀ z ∈ I, centralAction R L M z m = 0

variable {m n : M}

/-- A vector is finite under the centre when an ideal with quotient finite over `R` kills it. -/
theorem isCenterFinite_iff :
    IsCenterFinite R L m ↔
      ∃ I : Ideal Z, Module.Finite R (Z ⧸ I) ∧ ∀ z ∈ I, centralAction R L M z m = 0 :=
  Iff.rfl

/-- A vector is finite under the centre iff the range of the central action
evaluated at that vector is a finitely generated `R`-submodule. -/
theorem isCenterFinite_iff_fg_range :
    IsCenterFinite R L m ↔ (LinearMap.range ((centralAction R L M).toLinearMap.flip m)).FG := by
  rw [isCenterFinite_iff, Submodule.range_fg_iff_ker_cofg]
  constructor
  · rintro ⟨I, hI, hm⟩
    refine Submodule.CoFG.of_le (fun z hz ↦ ?_)
      ((Submodule.cofg_restrictScalars_iff_finite_quotient R I).mpr hI)
    rw [LinearMap.mem_ker, LinearMap.flip_apply, AlgHom.toLinearMap_apply]
    exact hm z hz
  · intro h
    let I : Ideal Z := (Ideal.torsionOf (Module.End R M) M m).comap
      (centralAction R L M : Z →+* Module.End R M)
    have mem (z : Z) : z ∈ I ↔ centralAction R L M z m = 0 := by
      simp only [I, Ideal.mem_comap, Ideal.mem_torsionOf_iff, Module.End.smul_def,
        AlgHom.coe_toRingHom]
    refine ⟨I, (Submodule.cofg_restrictScalars_iff_finite_quotient R I).mp ?_,
      fun z ↦ (mem z).mp⟩
    have hker : I.restrictScalars R = LinearMap.ker ((centralAction R L M).toLinearMap.flip m) := by
      ext z
      rw [Submodule.restrictScalars_mem, mem, LinearMap.mem_ker, LinearMap.flip_apply,
        AlgHom.toLinearMap_apply]
    rwa [hker]

namespace IsCenterFinite

@[simp]
theorem zero : IsCenterFinite R L (0 : M) := by
  rw [isCenterFinite_iff_fg_range, ← LinearMap.hasFiniteRange_iff_range, map_zero]
  exact LinearMap.HasFiniteRange.zero

/-- Each vector in a Noetherian module over the base ring is finite under the centre. -/
theorem of_isNoetherian [IsNoetherian R M] : IsCenterFinite R L m :=
  isCenterFinite_iff_fg_range.mpr (IsNoetherian.noetherian _)

/-- Each eigenspace for the centre consists of vectors finite under the centre. -/
theorem of_mem_centerEigenspace {χ : Z → R} (hm : m ∈ centerEigenspace R L M χ) :
    IsCenterFinite R L m := by
  rw [isCenterFinite_iff_fg_range]
  have h : LinearMap.range ((centralAction R L M).toLinearMap.flip m) = R ∙ m := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      refine Submodule.mem_span_singleton.mpr ⟨χ z, ?_⟩
      rw [LinearMap.flip_apply, AlgHom.toLinearMap_apply, centralAction_apply,
        mem_centerEigenspace.mp hm z]
    · refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨1, ?_⟩)
      rw [LinearMap.flip_apply, AlgHom.toLinearMap_apply, map_one, one_apply_eq_self]
  rw [h]
  exact Submodule.fg_span_singleton _

theorem add [IsNoetherianRing R] (hm : IsCenterFinite R L m) (hn : IsCenterFinite R L n) :
    IsCenterFinite R L (m + n) := by
  rw [isCenterFinite_iff_fg_range, ← LinearMap.hasFiniteRange_iff_range] at hm hn ⊢
  rw [map_add]
  exact hm.add hn

theorem smul (hm : IsCenterFinite R L m) (r : R) : IsCenterFinite R L (r • m) := by
  rw [isCenterFinite_iff_fg_range, ← LinearMap.hasFiniteRange_iff_range] at hm ⊢
  rw [map_smul]
  exact hm.smul r

theorem neg (hm : IsCenterFinite R L m) : IsCenterFinite R L (-m) := by
  simpa only [neg_one_smul] using hm.smul (-1 : R)

@[simp]
theorem neg_iff : IsCenterFinite R L (-m) ↔ IsCenterFinite R L m :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, neg⟩

theorem sub [IsNoetherianRing R] (hm : IsCenterFinite R L m) (hn : IsCenterFinite R L n) :
    IsCenterFinite R L (m - n) := by
  rw [sub_eq_add_neg]
  exact hm.add hn.neg

/-- A linear map carrying the central orbit onto the new central orbit preserves
finiteness. This applies in particular to covariance under automorphisms of the centre. -/
theorem map_of_intertwining (hm : IsCenterFinite R L m) (f : M →ₗ[R] N)
    {σ : Z → Z} (hσ : Function.Surjective σ)
    (hf : ∀ z, f (centralAction R L M z m) = centralAction R L N (σ z) (f m)) :
    IsCenterFinite R L (f m) := by
  rw [isCenterFinite_iff_fg_range] at hm ⊢
  convert hm.map f using 1
  apply SetLike.coe_injective
  rw [Submodule.map_coe, LinearMap.coe_range, LinearMap.coe_range, ← Set.range_comp]
  rw [← hσ.range_comp ((centralAction R L N).toLinearMap.flip (f m))]
  apply congrArg Set.range
  funext z
  simp only [Function.comp_apply, LinearMap.flip_apply, AlgHom.toLinearMap_apply]
  exact (hf z).symm

/-- A linear map intertwining the Lie actions along an automorphism `e` of the Lie algebra preserves
finiteness under the centre. For a group acting on a Lie module, `e` is the adjoint action. -/
theorem map_of_map_lie (hm : IsCenterFinite R L m) (e : L ≃ₗ⁅R⁆ L) (f : M →ₗ[R] N)
    (hf : ∀ x v, f ⁅x, v⁆ = ⁅e x, f v⁆) : IsCenterFinite R L (f m) :=
  hm.map_of_intertwining f (Subalgebra.centerCongr (mapEquiv R e)).surjective fun z ↦ by
    have h : (Subalgebra.centerCongr (mapEquiv R e) z : _) = mapEquiv R e z :=
      Subalgebra.centerCongr_apply_coe _ z
    rw [centralAction_apply, centralAction_apply, h,
      _root_.UniversalEnvelopingAlgebra.map_representation_of_map_lie e.toLieHom f hf,
      ← mapEquiv_toAlgHom, AlgEquiv.toAlgHom_apply]

/-- If a finitely generated submodule `W` consists of vectors finite under the centre `Z`, then the
submodule `Z W` is finitely generated. -/
theorem fg_map₂_centralAction {W : Submodule R M} (hW : W.FG)
    (hWc : ∀ w ∈ W, IsCenterFinite R L w) :
    (Submodule.map₂ (centralAction R L M).toLinearMap ⊤ W).FG := by
  obtain ⟨s, rfl⟩ := hW
  simp only [Submodule.span_eq_iSup_of_singleton_spans (s : Set M), Submodule.map₂_iSup_right]
  refine Submodule.fg_biSup s _ fun m hm ↦ ?_
  rw [Submodule.map₂_span_singleton_eq_map_flip, Submodule.map_top]
  exact isCenterFinite_iff_fg_range.1 (hWc m (Submodule.subset_span hm))

theorem lie (hm : IsCenterFinite R L m) (x : L) : IsCenterFinite R L ⁅x, m⁆ :=
  hm.map_of_intertwining (LieModule.toEnd R L M x) Function.surjective_id
    fun z ↦ (centralAction_lie z x m).symm

theorem map (hm : IsCenterFinite R L m) (f : M →ₗ⁅R,L⁆ N) : IsCenterFinite R L (f m) :=
  hm.map_of_intertwining f.toLinearMap Function.surjective_id fun z ↦ map_centralAction f z m

theorem of_injective {f : M →ₗ⁅R,L⁆ N} (hm : IsCenterFinite R L (f m))
    (hf : Function.Injective f) : IsCenterFinite R L m := by
  obtain ⟨I, hI, hm⟩ := hm
  refine ⟨I, hI, fun z hz ↦ hf ?_⟩
  rw [map_centralAction, hm z hz, map_zero]

end IsCenterFinite

variable (R L M) in
/-- Vectors finite under the enveloping centre form a Lie submodule over a Noetherian base. -/
def centerFiniteSubmodule [IsNoetherianRing R] : LieSubmodule R L M where
  carrier := {m | IsCenterFinite R L m}
  zero_mem' := IsCenterFinite.zero
  add_mem' := IsCenterFinite.add
  smul_mem' r _ hm := hm.smul r
  lie_mem {x _} hm := hm.lie x

@[simp]
theorem mem_centerFiniteSubmodule [IsNoetherianRing R] :
    m ∈ centerFiniteSubmodule R L M ↔ IsCenterFinite R L m :=
  (Iff.rfl)

/-- Over a Noetherian ring, finitely many vectors that are finite under the centre are killed,
together with their `R`-span, by a single ideal with quotient finite over `R`. -/
theorem exists_ideal_forall_mem_span_centralAction_eq_zero [IsNoetherianRing R] {s : Set M}
    (hs : s.Finite) (h : ∀ m ∈ s, IsCenterFinite R L m) :
    ∃ I : Ideal Z, Module.Finite R (Z ⧸ I) ∧
      ∀ z ∈ I, ∀ m ∈ Submodule.span R s, centralAction R L M z m = 0 := by
  suffices ∃ I : Ideal Z, Module.Finite R (Z ⧸ I) ∧ ∀ z ∈ I, ∀ m ∈ s, centralAction R L M z m = 0 by
    obtain ⟨I, hI, hs⟩ := this
    exact ⟨I, hI, fun z hz _ hm ↦
      (Submodule.span_le (p := LinearMap.ker (centralAction R L M z))).2 (hs z hz) hm⟩
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨⊤, inferInstance, by simp⟩
  | insert _ _ ih =>
    obtain ⟨I, hI, hx⟩ := h _ (Set.mem_insert _ _)
    obtain ⟨J, hJ, hs⟩ := ih fun m hm ↦ h m (Set.mem_insert_of_mem _ hm)
    refine ⟨I ⊓ J, ?_, fun z hz ↦ Set.forall_mem_insert.2 ⟨hx z hz.1, hs z hz.2⟩⟩
    exact (Submodule.cofg_restrictScalars_iff_finite_quotient R (I ⊓ J)).1 <|
      ((Submodule.cofg_restrictScalars_iff_finite_quotient R I).2 hI).inf
        ((Submodule.cofg_restrictScalars_iff_finite_quotient R J).2 hJ)

end TauCeti.UniversalEnvelopingAlgebra
