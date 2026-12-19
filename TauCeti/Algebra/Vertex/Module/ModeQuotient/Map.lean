/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Basic
public import TauCeti.Algebra.Vertex.Module.Pullback

/-!
# Vertex morphisms on the derivative mode quotient

A morphism of formal vertex algebras commutes with translation. Applying it to each
coefficient of the finitely supported mode space therefore respects the derivative relation
and induces a linear map on the canonical mode quotient. These maps preserve identity and
composition, and intertwine pullback of every full weak-module action.

Surjectivity on states gives surjectivity of the quotient map. A representative lies in its kernel
exactly when its image is a target derivative relation, and the quotient map is injective exactly
when the morphism reflects every target derivative relation. State injectivity alone does not
suffice.

The derivative and quotient descent follow the mode-space construction in Popov's Lean_VOA,
`VOA/Modules/ZhuVermaAnArchVhat.lean` and its ModeData and RepMU companions, revision
faedf8eb9e3fe275d3ac09e645aac694e496e965. The varying-vertex-algebra morphism is a derived
extension using the native morphism's translation identity. Popov formalized the source;
Leonardo Rastelli contributed the informal mathematics.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §3.2.
-/

public section
noncomputable section

namespace TauCeti.FormalVertexAxioms.Hom

variable {R V W U : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup U] [Module R U]
  {A : FormalVertexAxioms R V} {B : FormalVertexAxioms R W}
  {C : FormalVertexAxioms R U}

private theorem mapRange_comp_modeDerivation (f : A.Hom B) :
    (Finsupp.mapRange.linearMap f.toLinearMap).comp A.modeDerivation =
      B.modeDerivation.comp (Finsupp.mapRange.linearMap f.toLinearMap) := by
  apply Finsupp.lhom_ext
  intro m a
  simp only [LinearMap.comp_apply, modeDerivation_single, map_add, map_smul,
    Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, coe_toLinearMap,
    map_translation]

private theorem range_modeDerivation_le_comap (f : A.Hom B) :
    LinearMap.range A.modeDerivation ≤
      (LinearMap.range B.modeDerivation).comap
        (Finsupp.mapRange.linearMap f.toLinearMap) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨Finsupp.mapRange.linearMap f.toLinearMap y,
    (LinearMap.congr_fun (mapRange_comp_modeDerivation f) y).symm⟩

/-- A vertex morphism maps the derivative mode quotient by applying it to each state. -/
def modeQuotientMap (f : A.Hom B) : ModeQuotient A →ₗ[R] ModeQuotient B :=
  (LinearMap.range A.modeDerivation).mapQ (LinearMap.range B.modeDerivation)
    (Finsupp.mapRange.linearMap f.toLinearMap) (range_modeDerivation_le_comap f)

/-- The induced map evaluates by the canonical quotient map on a finite mode vector. -/
@[simp]
theorem modeQuotientMap_mk (f : A.Hom B) (y : ℤ →₀ V) :
    f.modeQuotientMap (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (Finsupp.mapRange.linearMap f.toLinearMap y) :=
  (rfl)

/-- Every integer-indexed generator maps to the generator of the image state. -/
@[simp]
theorem modeQuotientMap_generator (f : A.Hom B) (a : V) (m : ℤ) :
    f.modeQuotientMap (ModeQuotient.generator A a m) =
      ModeQuotient.generator B (f a) m := by
  simp only [← ModeQuotient.mk_single, modeQuotientMap_mk,
    Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, coe_toLinearMap]

/-- The identity vertex morphism induces the identity on the mode quotient. -/
@[simp]
theorem modeQuotientMap_id (A : FormalVertexAxioms R V) :
    (Hom.id A).modeQuotientMap = LinearMap.id := by
  simpa only [modeQuotientMap, toLinearMap_id, Finsupp.mapRange.linearMap_id] using
    Submodule.mapQ_id (LinearMap.range A.modeDerivation)

/-- Mode-quotient maps preserve composition of vertex morphisms. -/
@[simp]
theorem modeQuotientMap_comp (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).modeQuotientMap = g.modeQuotientMap.comp f.modeQuotientMap := by
  simpa only [modeQuotientMap, toLinearMap_comp, Finsupp.mapRange.linearMap_comp] using
    (Submodule.mapQ_comp (LinearMap.range A.modeDerivation)
      (LinearMap.range B.modeDerivation) (LinearMap.range C.modeDerivation)
      (Finsupp.mapRange.linearMap f.toLinearMap) (Finsupp.mapRange.linearMap g.toLinearMap)
      (range_modeDerivation_le_comap f) (range_modeDerivation_le_comap g))

/-- Surjectivity on states gives surjectivity on all translation quotient classes. -/
theorem modeQuotientMap_surjective (f : A.Hom B) (hf : Function.Surjective f) :
    Function.Surjective f.modeQuotientMap := by
  have hmap : Function.Surjective (Finsupp.mapRange.linearMap (α := ℤ) f.toLinearMap) :=
    Finsupp.mapRange_surjective f.toLinearMap (map_zero _) hf
  apply LinearMap.range_eq_top.1
  rw [modeQuotientMap, Submodule.range_mapQ, LinearMap.range_eq_top.2 hmap,
    Submodule.map_top, LinearMap.range_eq_top.2
      (LinearMap.range B.modeDerivation).mkQ_surjective]

/-- A representative is killed exactly when its image is a target derivative relation. -/
theorem modeQuotientMap_mk_mem_ker_iff (f : A.Hom B) (x : ℤ →₀ V) :
    (Submodule.Quotient.mk x : ModeQuotient A) ∈ LinearMap.ker f.modeQuotientMap ↔
      Finsupp.mapRange.linearMap f.toLinearMap x ∈ LinearMap.range B.modeDerivation := by
  rw [LinearMap.mem_ker, modeQuotientMap_mk, Submodule.Quotient.mk_eq_zero]

section WeakModuleAction

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Pulling back a full weak module pulls back its entire mode-quotient action. -/
@[simp]
theorem modeQuotientAction_pullback (f : A.Hom B) (P : B.WeakModule M) :
    ModeQuotient.action A (P.pullback f) =
      (ModeQuotient.action B P).comp f.modeQuotientMap := by
  apply ModeQuotient.ext A
  intro a m
  simp only [LinearMap.comp_apply, modeQuotientMap_generator,
    ModeQuotient.action_generator, WeakModule.pullback_field, coe_toLinearMap]

end WeakModuleAction

/-- Injectivity is equivalent to reflection of all target mode-derivative relations. -/
theorem modeQuotientMap_injective_iff (f : A.Hom B) :
    Function.Injective f.modeQuotientMap ↔
      ∀ x : ℤ →₀ V, Finsupp.mapRange.linearMap f.toLinearMap x ∈
        LinearMap.range B.modeDerivation → x ∈ LinearMap.range A.modeDerivation := by
  constructor
  · intro hf x hx
    rw [← Submodule.Quotient.mk_eq_zero]
    apply hf
    simpa only [modeQuotientMap_mk, map_zero, Submodule.Quotient.mk_eq_zero] using hx
  · intro hreflect
    rw [← LinearMap.ker_eq_bot]
    apply bot_unique
    intro q hq
    obtain ⟨x, rfl⟩ := (LinearMap.range A.modeDerivation).mkQ_surjective q
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    apply hreflect x
    simpa only [LinearMap.mem_ker, Submodule.mkQ_apply, modeQuotientMap_mk,
      Submodule.Quotient.mk_eq_zero] using hq


end TauCeti.FormalVertexAxioms.Hom
