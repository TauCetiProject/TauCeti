/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.Basic
public import TauCeti.RingTheory.Finiteness.Cofinite
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Lie.UniversalEnveloping.CenterFinite
import TauCeti.Algebra.Lie.UniversalEnveloping.Module
import TauCeti.RingTheory.Ideal.Quotient.Finite
import Mathlib.Algebra.Module.LinearMap.FiniteRange
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Vectors finite under the enveloping centre

A vector of a Lie module is finite under the centre of the universal enveloping
algebra if some ideal of the centre of finite codimension annihilates it.
Equivalently, its orbit under the centre spans a finitely generated submodule
over the base ring. More generally, the images of a finitely generated submodule of such vectors
under the centre together span a finitely generated submodule. Negation preserves this condition
over every base ring. Over a Noetherian ring it is also stable under sums and differences and
defines a Lie submodule, and a single ideal kills finitely many such vectors. The condition can then
be tested on the images under finitely many homomorphisms that have no common kernel on the orbit of
the vector under the centre. On the vectors killed by one ideal of finite codimension, every element
of the centre satisfies a monic polynomial equation
(`exists_monic_forall_aeval_centralAction_eq_zero`). A linear map that intertwines the actions of
two Lie algebras along an isomorphism preserves the condition (`IsCenterFinite.map_of_map_lie`).
Over a Noetherian ring so does one that intertwines them along a surjection onto the Lie algebra of
the source (`IsCenterFinite.map_of_surjective_of_map_lie`), as for the inflation from a quotient.

For automorphic forms this is a condition on one function at a time. The ideal
may depend on the function. The result on intertwining the centre allows the
action on the centre itself to be nontrivial, as can happen for translations
by elements outside the identity component. More generally the centres of two Lie algebras may be
compared through a finite homomorphism (`IsCenterFinite.map_of_finite`), such as the relative
Harish-Chandra homomorphism to the centre of a Levi subalgebra.

For a finite-dimensional Lie algebra over a field of positive characteristic, a finite-dimensional
space of such vectors generates a finite-dimensional Lie submodule
(`IsCenterFinite.finiteDimensional_lieSpan_of_charP`).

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

section ChangeOfLieAlgebra

variable {L' N' : Type*} [LieRing L'] [LieAlgebra R L']
  [AddCommGroup N'] [Module R N'] [LieRingModule L' N'] [LieModule R L' N']

/-- A linear map carrying the central orbit onto the new central orbit preserves
finiteness. The target may be a module over another Lie algebra. This applies in particular to
covariance under automorphisms of the centre. -/
theorem map_of_intertwining (hm : IsCenterFinite R L m) (f : M →ₗ[R] N')
    {σ : Z → Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R L')}
    (hσ : Function.Surjective σ)
    (hf : ∀ z, f (centralAction R L M z m) = centralAction R L' N' (σ z) (f m)) :
    IsCenterFinite R L' (f m) := by
  rw [isCenterFinite_iff_fg_range] at hm ⊢
  convert hm.map f using 1
  apply SetLike.coe_injective
  rw [Submodule.map_coe, LinearMap.coe_range, LinearMap.coe_range, ← Set.range_comp]
  rw [← hσ.range_comp ((centralAction R L' N').toLinearMap.flip (f m))]
  apply congrArg Set.range
  funext z
  simp only [Function.comp_apply, LinearMap.flip_apply, AlgHom.toLinearMap_apply]
  exact (hf z).symm

/-- A linear map intertwining the Lie actions along an isomorphism `e` of Lie algebras preserves
finiteness under the centre. For a group acting on a Lie module, `e` is the adjoint action. -/
theorem map_of_map_lie (hm : IsCenterFinite R L m) (e : L ≃ₗ⁅R⁆ L') (f : M →ₗ[R] N')
    (hf : ∀ x v, f ⁅x, v⁆ = ⁅e x, f v⁆) : IsCenterFinite R L' (f m) :=
  hm.map_of_intertwining f (Subalgebra.centerCongr (mapEquiv R e)).surjective
    fun z ↦ map_centralAction_of_map_lie e f hf z m

/-- **Inflation preserves finiteness under the centre.** Let `p : L' → L` be a surjective
homomorphism of Lie algebras over a Noetherian ring. A linear map from an `L`-module to an
`L'`-module that intertwines the action of `p x` with that of `x` takes vectors finite under the
centre of `U(L)` to vectors finite under the centre of `U(L')`. The centre of `U(L')` need not map
onto that of `U(L)`. -/
theorem map_of_surjective_of_map_lie [IsNoetherianRing R] (hm : IsCenterFinite R L m)
    (p : L' →ₗ⁅R⁆ L) (hp : Function.Surjective p) (f : M →ₗ[R] N')
    (hf : ∀ x v, f ⁅p x, v⁆ = ⁅x, f v⁆) : IsCenterFinite R L' (f m) := by
  rw [isCenterFinite_iff_fg_range] at hm ⊢
  refine (hm.map f).of_le ?_
  rintro _ ⟨z, rfl⟩
  -- `L'` acts on `M` through `p`; then `f` is a homomorphism of `L'`-modules.
  let _ : LieRingModule L' M := LieRingModule.compLieHom M p
  have _ : LieModule R L' M := LieModule.compLieHom M p
  have h₁ : representation R L' M (z : _root_.UniversalEnvelopingAlgebra R L') m =
      representation R L M (UniversalEnvelopingAlgebra.map R p z) m :=
    _root_.UniversalEnvelopingAlgebra.map_representation_of_map_lie p LinearMap.id
      (fun x v ↦ LieRingModule.compLieHom_apply M p x v) z m
  have h₂ := map_representation R L' M N' { f with map_lie' := hf _ _ } z m
  have hz : UniversalEnvelopingAlgebra.map R p z ∈
      Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R L) :=
    Subalgebra.map_center_le_center (map_surjective_of_surjective R p hp)
      (Subalgebra.mem_map.2 ⟨z, z.property, rfl⟩)
  refine ⟨_, ⟨⟨_, hz⟩, rfl⟩, ?_⟩
  simp only [LinearMap.flip_apply, AlgHom.toLinearMap_apply, centralAction_apply]
  rw [← h₁]
  exact h₂

/-- A linear map from an `L`-module to an `L'`-module which intertwines the actions of the two
centres on `m` through a finite homomorphism `μ : Z(U(L)) → Z(U(L'))` preserves finiteness of `m`
under the centre. -/
theorem map_of_finite (hm : IsCenterFinite R L m)
    {μ : Z →ₐ[R] Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R L')} (hμ : μ.Finite)
    (f : M →ₗ[R] N')
    (hf : ∀ z, f (centralAction R L M z m) = centralAction R L' N' (μ z) (f m)) :
    IsCenterFinite R L' (f m) := by
  obtain ⟨I, hI, hIm⟩ := isCenterFinite_iff.1 hm
  let J := (Ideal.torsionOf (Module.End R N') N' (f m)).comap
    (centralAction R L' N' :
      Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R L') →+* Module.End R N')
  have hJ (w) : w ∈ J ↔ centralAction R L' N' w (f m) = 0 := by
    rw [Ideal.mem_comap, Ideal.mem_torsionOf_iff, RingHom.coe_coe, Module.End.smul_def]
  let _ := μ.toAlgebra
  have : IsScalarTower R Z (Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R L')) :=
    .of_algebraMap_eq' μ.comp_algebraMap.symm
  have : Module.Finite Z (Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R L')) := by
    rwa [← RingHom.finite_algebraMap, RingHom.algebraMap_toAlgebra]
  have h : I.map (algebraMap Z _) ≤ J := Ideal.map_le_iff_le_comap.2 fun z hz ↦ by
    rw [Ideal.mem_comap, hJ, AlgHom.algebraMap_toAlgebra_apply, ← hf, hIm z hz, map_zero]
  exact isCenterFinite_iff.2 ⟨J, finite_quotient_of_map_algebraMap_le h hI, fun z hz ↦ (hJ z).1 hz⟩

end ChangeOfLieAlgebra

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

/-- For a finite-dimensional Lie algebra `L` over a field of positive characteristic, a
finite-dimensional space of vectors finite under the centre generates a finite-dimensional Lie
submodule, because `U(L)` is finite over its centre. -/
theorem finiteDimensional_lieSpan_of_charP {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (p : ℕ) [Fact p.Prime] [CharP K p] {W : Submodule K M} [FiniteDimensional K W]
    (hWc : ∀ w ∈ W, IsCenterFinite K L w) :
    FiniteDimensional K (LieSubmodule.lieSpan K L (W : Set M)) := by
  let _ : Module (_root_.UniversalEnvelopingAlgebra K L) M := asModule K L M
  have : IsScalarTower K (_root_.UniversalEnvelopingAlgebra K L) M := isScalarTower_asModule K L M
  let r := (representation K L M).toLinearMap
  let c := (centralAction K L M).toLinearMap
  obtain ⟨s, hs⟩ := (moduleFinite_over_center K L p).fg_top
  have : FiniteDimensional K
      (Submodule.map₂ r (Submodule.span K s) (Submodule.map₂ c ⊤ W)) :=
    Module.Finite.iff_fg.2 ((Submodule.fg_span s.finite_toSet).map₂ r
      (fg_map₂_centralAction (Module.Finite.iff_fg.1 inferInstance) hWc))
  -- `U(L) W` is contained in the span of the finitely many translates `s (Z W)`.
  refine Submodule.finiteDimensional_of_le
    (S₂ := Submodule.map₂ r (Submodule.span K s) (Submodule.map₂ c ⊤ W)) fun m hm ↦ ?_
  rw [LieSubmodule.mem_toSubmodule, ← mem_lieSubmoduleOrderIso (asModule_ι_smul K L M),
    lieSubmoduleOrderIso_lieSpan] at hm
  induction hm using Submodule.closure_induction with
  | zero => exact zero_mem _
  | add _ _ _ _ hx hy => exact add_mem hx hy
  | smul_mem u w hw =>
    rw [asModule_smul_def]
    replace hw : w ∈ Submodule.map₂ c ⊤ W := by
      simpa [c] using Submodule.apply_mem_map₂ c (Submodule.mem_top (x := 1)) hw
    have hu : u ∈ Submodule.span (Subalgebra.center K (_root_.UniversalEnvelopingAlgebra K L))
      (s : Set (_root_.UniversalEnvelopingAlgebra K L)) := hs ▸ Submodule.mem_top
    induction hu using Submodule.span_induction generalizing w with
    | mem u hu => exact Submodule.apply_mem_map₂ r (Submodule.subset_span hu) hw
    | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
    | add u v _ _ hu hv => rw [map_add, LinearMap.add_apply]; exact add_mem (hu w hw) (hv w hw)
    | smul z u _ hu =>
      have hz : representation K L M (z • u) w = representation K L M u (c z w) := by
        simp [c, Subalgebra.smul_def, ← mul_apply_eq_comp, ← map_mul,
          Subalgebra.mem_center_iff.1 z.property u]
      have hzw : Submodule.map₂ c ⊤ W ≤ (Submodule.map₂ c ⊤ W).comap (c z) :=
        Submodule.map₂_le.2 fun z' _ w hw ↦ by
          simpa [c] using Submodule.apply_mem_map₂ c (Submodule.mem_top (x := z * z')) hw
      exact hz ▸ hu _ (hzw hw)

/- The receiver is `hm`, not `u`. The full name tells the dot-notation lint that this lemma belongs
to the Tau Ceti predicate `IsCenterFinite` and not to Mathlib's enveloping algebra. -/
/-- The enveloping algebra preserves finiteness under its centre. -/
theorem _root_.TauCeti.UniversalEnvelopingAlgebra.IsCenterFinite.representation
    (hm : IsCenterFinite R L m) (u : _root_.UniversalEnvelopingAlgebra R L) :
    IsCenterFinite R L (UniversalEnvelopingAlgebra.representation R L M u m) :=
  hm.map_of_intertwining (UniversalEnvelopingAlgebra.representation R L M u)
    Function.surjective_id fun z ↦ (centralAction_representation z u m).symm

theorem lie (hm : IsCenterFinite R L m) (x : L) : IsCenterFinite R L ⁅x, m⁆ := by
  simpa only [representation_ι_apply] using hm.representation (.ι R x)

theorem map (hm : IsCenterFinite R L m) (f : M →ₗ⁅R,L⁆ N) : IsCenterFinite R L (f m) :=
  hm.map_of_intertwining f.toLinearMap Function.surjective_id fun z ↦ map_centralAction f z m

theorem of_injective {f : M →ₗ⁅R,L⁆ N} (hm : IsCenterFinite R L (f m))
    (hf : Function.Injective f) : IsCenterFinite R L m := by
  obtain ⟨I, hI, hm⟩ := hm
  refine ⟨I, hI, fun z hz ↦ hf ?_⟩
  rw [map_centralAction, hm z hz, map_zero]

/-- Over a Noetherian ring, a vector is finite under the centre if its images under finitely many
homomorphisms are, provided that no nonzero vector in its orbit under the centre is in the kernel of
all these maps. -/
theorem of_disjoint_iInf_ker [IsNoetherianRing R] {ι : Type*} [Finite ι]
    {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] [∀ i, LieRingModule L (N i)]
    [∀ i, LieModule R L (N i)] (f : ∀ i, M →ₗ⁅R,L⁆ N i)
    (hf : Disjoint (LinearMap.range ((centralAction R L M).toLinearMap.flip m))
      (⨅ i, LinearMap.ker (f i).toLinearMap))
    (hm : ∀ i, IsCenterFinite R L (f i m)) : IsCenterFinite R L m := by
  simp only [isCenterFinite_iff_fg_range, Submodule.range_fg_iff_ker_cofg] at hm ⊢
  refine Submodule.CoFG.of_le (fun z hz ↦ ?_)
    (Submodule.CoFG.sInf_of_finite (Set.finite_range _) (Set.forall_mem_range.mpr hm))
  refine LinearMap.mem_ker.mpr (Submodule.disjoint_def.mp hf _ (LinearMap.mem_range_self _ z) ?_)
  refine (Submodule.mem_iInf _).mpr fun i ↦ ?_
  have hi := (Submodule.mem_sInf.mp hz) _ ⟨i, rfl⟩
  simpa [map_centralAction] using hi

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

/-- **A central element satisfies a monic equation on the vectors killed by a cofinite ideal.** Let
`I` be an ideal of the enveloping centre with quotient finite over `R`, and let `R` be finite over a
subring `k`, for instance `ℂ` over `ℝ`. For every `z` in the centre there is a monic polynomial over
`k` whose value at the action of `z` is zero on all vectors killed by `I`. -/
theorem exists_monic_forall_aeval_centralAction_eq_zero (k : Type*) [CommRing k] [Algebra k R]
    [Module.Finite k R] [Module k M] [IsScalarTower k R M] {I : Ideal Z}
    (hI : Module.Finite R (Z ⧸ I)) (z : Z) :
    ∃ q : Polynomial k, q.Monic ∧ ∀ m : M, (∀ w ∈ I, centralAction R L M w m = 0) →
      Polynomial.aeval (centralAction R L M z) q m = 0 := by
  let : Algebra k Z := .compHom _ (algebraMap k R)
  have : IsScalarTower k R Z := .of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite k (Z ⧸ I) := .trans R _
  obtain ⟨q, hq, hqz⟩ := I.exists_monic_aeval_mem (R := k) z
  refine ⟨q, hq, fun m hm ↦ ?_⟩
  have h : Polynomial.aeval (centralAction R L M z) q =
      centralAction R L M (Polynomial.aeval z q) :=
    Polynomial.aeval_algHom_apply ((centralAction R L M).restrictScalars k) z q
  rw [h, hm _ hqz]

end TauCeti.UniversalEnvelopingAlgebra
