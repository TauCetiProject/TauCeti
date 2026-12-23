/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.GorensteinProjective.Presentation
public import TauCeti.Algebra.Homology.TotallyAcyclic.Projective
public import Mathlib.LinearAlgebra.Unimodular
public import Mathlib.RingTheory.Jacobson.Radical

/-!
# Projective kernels of extensions of Gorenstein-projective modules

Every short exact sequence with a projective kernel and a Gorenstein-projective quotient
splits. This is the vanishing of degree-one extensions of a Gorenstein-projective module by a
projective module, and is the input for identifying finite projectives as relative injectives in
the Gorenstein-projective exact category. Maps into projectives therefore extend across short
exact sequences with Gorenstein-projective quotient.

No noetherian or self-injectivity hypothesis is required, and the ring and module universes are
independent. Taking the ring to be `Rᵐᵒᵖ` gives the result for right `R`-modules.

Over a nontrivial commutative ring, if the kernel of such a sequence of modules in the universe of
the ring lies in the Jacobson radical times the middle term, as for the first syzygy in a minimal
resolution, then the kernel has no unimodular element, that is, no nonzero free direct summand
(`TauCeti.IsGorensteinProjective.not_isUnimodular_of_range_le_jacobson_smul`): a functional taking
the value `1` would extend to the middle term and take a value in the radical there.

## References

* Ragnar-Olaf Buchweitz, *Maximal Cohen–Macaulay Modules and Tate Cohomology*, Section 4.
* Edgar E. Enochs and Overtoun M. G. Jenda, *Relative Homological Algebra*, Section 10.2.
-/

public section

open CategoryTheory Limits Preadditive

universe v u

namespace TauCeti

variable {A : Type u} [Ring A]

/-- A short exact sequence with projective kernel and Gorenstein-projective quotient
admits a splitting. The middle term need not be assumed Gorenstein-projective. -/
theorem IsGorensteinProjective.nonempty_splitting_of_projective
    {S : ShortComplex (ModuleCat.{v} A)} (hN : IsGorensteinProjective A S.X₃)
    (hS : S.ShortExact) [Module.Projective A S.X₁] :
    Nonempty S.Splitting := by
  obtain ⟨P, hP, ⟨e⟩⟩ := (isGorensteinProjective_iff S.X₃).mp hN
  let T := ShortComplex.mk (P.iCycles (-1)) (P.toCycles (-1) 0) (P.iCycles_toCycles (-1) 0)
  have hT : T.ShortExact := by
    simpa only [HomologicalComplex.cyclesShortComplex_def] using
      P.cyclesShortComplex_shortExact (-1) 0 (by simp) (hP.acyclic 0)
  have := hS.mono_f
  have := hS.epi_g
  have := hT.epi_g
  have := hP.projective (-1)
  let l := Projective.factorThru (T.g ≫ e.hom) S.g
  have hl : l ≫ S.g = T.g ≫ e.hom := Projective.factorThru_comp _ _
  have hz : T.f ≫ l ≫ S.g = 0 := by rw [hl, ← Category.assoc, T.zero, zero_comp]
  let k := hS.exact.lift (T.f ≫ l) hz
  obtain ⟨q, hq⟩ := hP.exists_extend_iCycles (-1) k.hom
  have hq' : T.f ≫ ModuleCat.ofHom q = k := ModuleCat.hom_ext hq
  -- Correct the lifted map by an extension of its restriction to the cycles.
  have hc : T.f ≫ (l - ModuleCat.ofHom q ≫ S.f) = 0 := by
    rw [comp_sub, ← Category.assoc, hq', hS.exact.lift_f, sub_self]
  let s := hT.exact.desc (l - ModuleCat.ofHom q ≫ S.f) hc
  have hs : s ≫ S.g = e.hom := by
    apply (cancel_epi T.g).mp
    rw [← Category.assoc, hT.exact.g_desc, sub_comp, hl, Category.assoc,
      S.zero, comp_zero, sub_zero]
  refine ⟨ShortComplex.Splitting.ofExactOfSection S hS.exact (e.inv ≫ s) ?_ hS.mono_f⟩
  rw [Category.assoc, hs, e.inv_hom_id]

/-- Maps into a projective module extend across a short exact sequence with
Gorenstein-projective quotient. The middle module need not be Gorenstein-projective. -/
theorem IsGorensteinProjective.exists_extend
    {S : ShortComplex (ModuleCat.{v} A)} (hN : IsGorensteinProjective A S.X₃)
    (hS : S.ShortExact) (Q : ModuleCat.{v} A) [Module.Projective A Q]
    (f : S.X₁ ⟶ Q) : ∃ g : S.X₂ ⟶ Q, S.f ≫ g = f := by
  let sq := IsPushout.of_hasPushout S.f f
  have hT := shortExact_cobaseChange hS sq
  obtain ⟨s⟩ := IsGorensteinProjective.nonempty_splitting_of_projective
    (S := ShortComplex.mk (pushout.inr S.f f) (cobaseChangeπ S sq) (by simp)) hN hT
  refine ⟨pushout.inl S.f f ≫ s.r, ?_⟩
  rw [← Category.assoc, pushout.condition, Category.assoc]
  simpa using congrArg (f ≫ ·) s.f_r

/-- If `0 ⟶ K ⟶ F ⟶ N ⟶ 0` is short exact with `N` Gorenstein-projective and `K` contained in the
Jacobson radical times `F`, then no element of `K` is unimodular: `K` has no nonzero free direct
summand. -/
theorem IsGorensteinProjective.not_isUnimodular_of_range_le_jacobson_smul {R : Type u}
    [CommRing R] [Nontrivial R] {S : ShortComplex (ModuleCat.{u} R)}
    (hN : IsGorensteinProjective R S.X₃) (hS : S.ShortExact)
    (hf : LinearMap.range S.f.hom ≤ Ring.jacobson R • ⊤) (x : S.X₁) :
    ¬ Module.IsUnimodular R x := by
  intro hx
  obtain ⟨φ, hφ⟩ := Module.isUnimodular_iff.1 hx
  -- Extend the functional `φ` to `F`; its value at `x ∈ J F` then lies in `J`.
  obtain ⟨g, hg⟩ := hN.exists_extend hS (ModuleCat.of R R) (ModuleCat.ofHom φ)
  have h1 : g.hom (S.f.hom x) = 1 := by
    rw [← hφ]
    exact congrArg (fun k ↦ k.hom x) hg
  have hmem := Submodule.smul_top_le_comap_smul_top (Ring.jacobson R) g.hom (hf ⟨x, rfl⟩)
  rw [Submodule.mem_comap, h1, Ideal.smul_eq_mul, Ideal.mul_top] at hmem
  exact (Ring.jacobson_lt_top (R := R)).ne ((Ideal.eq_top_iff_one _).2 hmem)

end TauCeti
