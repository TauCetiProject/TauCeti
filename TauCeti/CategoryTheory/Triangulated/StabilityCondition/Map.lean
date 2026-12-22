/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.Map
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.SupportProperty

/-!
# The image of a stability condition under a triangulated equivalence

Let `F : C ⥤ D` be an equivalence of pretriangulated categories that is a triangulated functor, and
let `v : K₀(C) →+ Λ` and `v' : K₀(D) →+ Λ'` be class maps. An additive isomorphism `g : Λ ≃+ Λ'` is
compatible with `F` when `v' ∘ K₀(F) = g ∘ v`. The pair `(F, g)` then carries a pre-stability
condition `(Z, P)` with respect to `v` to one with respect to `v'`, whose central charge is
`Z ∘ g⁻¹` and whose slicing is `φ ↦ F(P(φ))`, the essential image of the slice `P(φ)`. For `D = C`
and `v' = v` this is the action of triangulated autoequivalences, each with a compatible
automorphism of `Λ` (Bridgeland, Lemma 8.2).

An equivalence is given here by a functor `F` with `[F.IsEquivalence]`, as in
`TauCeti.Slicing.map`. For an autoequivalence `Φ : C ≌ C`, take `F = Φ.functor`: by
`TauCeti.TriangulatedK0.mapEquiv_toAddMonoidHom`, the homomorphism `TriangulatedK0.map Φ.functor` is
the one underlying `TriangulatedK0.mapEquiv Φ`, so `g` is compatible with `Φ.functor` exactly when
`v ∘ TriangulatedK0.mapEquiv Φ = g ∘ v`.

## Main definitions

* `TauCeti.PreStabilityCondition.map`, `TauCeti.StabilityCondition.map`: the image of a
  (pre-)stability condition under a triangulated equivalence and a compatible isomorphism of `Λ`.

## Main results

* `TauCeti.PreStabilityCondition.supportProperty_map_iff`: the image of `σ` has the support property
  with respect to `Q ∘ g_ℝ⁻¹` exactly when `σ` has it with respect to `Q`.
* `TauCeti.PreStabilityCondition.map_id`, `TauCeti.PreStabilityCondition.map_map`,
  `TauCeti.PreStabilityCondition.map_congr` and the same for `TauCeti.StabilityCondition`:
  compatibility with the identity, with composition of pairs and with isomorphisms of functors.
* `TauCeti.PreStabilityCondition.mass_map_obj`: the mass of `F.obj E` for the image of `σ` is the
  mass of `E` for `σ`. The extreme phases are treated in `TauCeti.Slicing.phiPlus_map_obj` and
  `TauCeti.Slicing.phiMinus_map_obj`.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Lemma 8.2.
* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2`, folder `DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/` (MIT licence):
  `actStabAut` in `Symmetry/Autoequivalence/Stability/Transport.lean` is the counterpart of
  `StabilityCondition.map`; `AutPair.act_id`, `act_mul` and `act_congr` in
  `Symmetry/Autoequivalence/Stability/ClassMap.lean` those of `StabilityCondition.map_id`, `map_map`
  and `map_congr`; `hlam_trans` in `Symmetry/Autoequivalence/Stability/Composition.lean` that of
  `TriangulatedK0.comp_map_comp`; `AutPair.act_charge` and `act_stabilityMass_functor_obj` in
  `Mass/Basic.lean` those of `PreStabilityCondition.Z_map_obj` and `mass_map_obj`. Its stability
  conditions are the locally finite ones, so the support property has no counterpart there.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated
open scoped TensorProduct

universe w w' w''

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
  {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [EssentiallySmall.{w'} D]
  {D' : Type*} [Category* D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ]
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D'] [EssentiallySmall.{w''} D']

/-- If `g` is compatible with `F`, then it carries the class of `E` to that of `F.obj E`. -/
private theorem classMap_of_obj {Λ Λ' : Type*} [AddZeroClass Λ] [AddZeroClass Λ']
    {v : TriangulatedK0.{w} C →+ Λ} {v' : TriangulatedK0.{w'} D →+ Λ'} {F : C ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] {g : Λ ≃+ Λ'} (h : v'.comp (TriangulatedK0.map F) = (g : Λ →+ Λ').comp v)
    (E : C) : v' (TriangulatedK0.of (F.obj E)) = g (v (TriangulatedK0.of E)) := by
  simpa using DFunLike.congr_fun h (TriangulatedK0.of E)

/-- If `g` is compatible with `F` and `g'` is compatible with `G`, then `g.trans g'` is compatible
with `F ⋙ G`. -/
theorem TriangulatedK0.comp_map_comp {Λ Λ' Λ'' : Type*} [AddZeroClass Λ] [AddZeroClass Λ']
    [AddZeroClass Λ''] {v : TriangulatedK0.{w} C →+ Λ} {v' : TriangulatedK0.{w'} D →+ Λ'}
    {v'' : TriangulatedK0.{w''} D' →+ Λ''} {F : C ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    {G : D ⥤ D'} [G.CommShift ℤ] [G.IsTriangulated] {g : Λ ≃+ Λ'} {g' : Λ' ≃+ Λ''}
    (h : v'.comp (map F) = (g : Λ →+ Λ').comp v)
    (h' : v''.comp (map G) = (g' : Λ' →+ Λ'').comp v') :
    v''.comp (map (F ⋙ G)) = (g.trans g' : Λ →+ Λ'').comp v := by
  ext x
  obtain ⟨E, rfl⟩ := of_surjective x
  simp [classMap_of_obj h', classMap_of_obj h]

namespace PreStabilityCondition

section AddZeroClass

variable {Λ Λ' Λ'' : Type*} [AddZeroClass Λ] [AddZeroClass Λ'] [AddZeroClass Λ'']
  {v : TriangulatedK0.{w} C →+ Λ} {v' : TriangulatedK0.{w'} D →+ Λ'}
  {v'' : TriangulatedK0.{w''} D' →+ Λ''}
  (σ : PreStabilityCondition v) (F : C ⥤ D) [F.IsEquivalence] [F.CommShift ℤ] [F.IsTriangulated]
  (g : Λ ≃+ Λ') (h : v'.comp (TriangulatedK0.map F) = (g : Λ →+ Λ').comp v)

/-- The image of a pre-stability condition `σ = (Z, P)` under a triangulated equivalence `F` and an
additive isomorphism `g` compatible with it: the central charge is `Z ∘ g⁻¹`, and the slice of phase
`φ` is the essential image under `F` of `P φ`. -/
def map : PreStabilityCondition v' where
  slicing := σ.slicing.map F
  Z := σ.Z.comp (g.symm : Λ' →+ Λ)
  mem_ray φ Y := by
    rw [Slicing.map_P]
    rintro ⟨E, hE, ⟨e⟩⟩ hY
    obtain ⟨m, hm, hZ⟩ := σ.mem_ray φ E hE fun hE' ↦ hY ((F.map_isZero hE').of_iso e.symm)
    refine ⟨m, hm, ?_⟩
    rw [← hZ, ← TriangulatedK0.of_congr e, classMap_of_obj h E]
    simp

/-- The slicing of `σ.map F g h` is the image of the slicing of `σ` under `F`. -/
@[simp]
lemma slicing_map : (σ.map F g h).slicing = σ.slicing.map F :=
  (rfl)

/-- The central charge of `σ.map F g h` is `Z ∘ g⁻¹`, for `Z` the central charge of `σ`. -/
@[simp]
lemma Z_map : (σ.map F g h).Z = σ.Z.comp (g.symm : Λ' →+ Λ) :=
  (rfl)

/-- The central charge of `F.obj E` for `σ.map F g h` is that of `E` for `σ`. -/
theorem Z_map_obj (E : C) :
    (σ.map F g h).Z (v' (TriangulatedK0.of (F.obj E))) = σ.Z (v (TriangulatedK0.of E)) := by
  simp [classMap_of_obj h E]

/-- The identity functor and the identity of `Λ` fix every pre-stability condition. -/
@[simp]
theorem map_id : σ.map (𝟭 C) (AddEquiv.refl Λ) (by ext; simp) = σ :=
  PreStabilityCondition.ext (by simp) (by ext; simp)

/-- The image under the composite of two compatible pairs is the image of the image. -/
@[simp]
theorem map_map (G : D ⥤ D') [G.IsEquivalence] [G.CommShift ℤ] [G.IsTriangulated] (g' : Λ' ≃+ Λ'')
    (h' : v''.comp (TriangulatedK0.map G) = (g' : Λ' →+ Λ'').comp v') :
    (σ.map F g h).map G g' h' =
      σ.map (F ⋙ G) (g.trans g') (TriangulatedK0.comp_map_comp h h') :=
  PreStabilityCondition.ext (by simp) (by ext; simp)

/-- Triangulated equivalences with isomorphic values on every object, such as isomorphic functors,
are compatible with the same `g` and have the same effect on pre-stability conditions. -/
theorem map_congr {F' : C ⥤ D} [F'.IsEquivalence] [F'.CommShift ℤ] [F'.IsTriangulated]
    (e : ∀ X : C, Nonempty (F.obj X ≅ F'.obj X)) :
    σ.map F g h = σ.map F' g (TriangulatedK0.map_congr F e ▸ h) :=
  PreStabilityCondition.ext (by simpa using σ.slicing.map_congr F e) (by simp)

/-- The mass of `F.obj E` for `σ.map F g h` is the mass of `E` for `σ`. -/
@[simp]
theorem mass_map_obj (E : C) : (σ.map F g h).mass (F.obj E) = σ.mass E := by
  obtain ⟨G⟩ := σ.slicing.nonempty_hnFiltration E
  let G' : HNFiltration (σ.map F g h).slicing.P (F.obj E) :=
    G.map F fun i ↦ by simpa using G.mem_factor i
  rw [mass_eq_sum_factor _ G', σ.mass_eq_sum_factor G]
  exact Fintype.sum_equiv (finCongr (G.map_n F _)) _ _ fun i ↦ by
    rw [G.map_factor, Z_map_obj, finCongr_apply]

end AddZeroClass

section SupportProperty

variable {Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ']
  {v : TriangulatedK0.{w} C →+ Λ} {v' : TriangulatedK0.{w'} D →+ Λ'}
  (σ : PreStabilityCondition v) (F : C ⥤ D) [F.IsEquivalence] [F.CommShift ℤ] [F.IsTriangulated]
  (g : Λ ≃+ Λ') (h : v'.comp (TriangulatedK0.map F) = (g : Λ →+ Λ').comp v)

/-- The real-linear extension of the central charge of `σ.map F g h` is `Z_ℝ ∘ g_ℝ⁻¹`. -/
@[simp]
theorem realCharge_map : (σ.map F g h).realCharge =
    σ.realCharge ∘ₗ ((g.toIntLinearEquiv.baseChange ℤ ℝ Λ Λ').symm : ℝ ⊗[ℤ] Λ' →ₗ[ℝ] ℝ ⊗[ℤ] Λ) := by
  ext
  simp

/-- `σ.map F g h` has the support property with respect to `Q ∘ g_ℝ⁻¹` exactly when `σ` has the
support property with respect to `Q`. -/
@[simp]
theorem supportProperty_map_iff {Q : QuadraticForm ℝ (ℝ ⊗[ℤ] Λ)} :
    (σ.map F g h).SupportProperty (Q.comp
      ((g.toIntLinearEquiv.baseChange ℤ ℝ Λ Λ').symm : ℝ ⊗[ℤ] Λ' →ₗ[ℝ] ℝ ⊗[ℤ] Λ)) ↔
      σ.SupportProperty Q := by
  rw [supportProperty_iff, supportProperty_iff]
  refine and_congr ?_ ⟨fun H φ E hE ↦ ?_, fun H φ Y ↦ ?_⟩
  · rw [(g.toIntLinearEquiv.baseChange ℤ ℝ Λ Λ').symm.surjective.forall]
    simp
  · simpa [classMap_of_obj h E] using H (φ := φ) (E := F.obj E) (by simpa using hE)
  · rw [slicing_map, Slicing.map_P]
    rintro ⟨E, hE, ⟨e⟩⟩
    rw [← TriangulatedK0.of_congr e]
    simpa [classMap_of_obj h E] using H hE

end SupportProperty

end PreStabilityCondition

namespace StabilityCondition

variable {Λ Λ' Λ'' : Type*} [AddCommGroup Λ] [AddCommGroup Λ'] [AddCommGroup Λ'']
  {v : TriangulatedK0.{w} C →+ Λ} {v' : TriangulatedK0.{w'} D →+ Λ'}
  {v'' : TriangulatedK0.{w''} D' →+ Λ''}
  (σ : StabilityCondition v) (F : C ⥤ D) [F.IsEquivalence] [F.CommShift ℤ] [F.IsTriangulated]
  (g : Λ ≃+ Λ') (h : v'.comp (TriangulatedK0.map F) = (g : Λ →+ Λ').comp v)

/-- The image of a stability condition `σ = (Z, P)` under a triangulated equivalence `F` and an
additive isomorphism `g` compatible with it: the image of its pre-stability condition, with central
charge `Z ∘ g⁻¹` and slices the essential images under `F` of those of `σ`. -/
def map : StabilityCondition v' where
  toPreStabilityCondition := σ.toPreStabilityCondition.map F g h
  exists_supportProperty :=
    let ⟨_, hQ⟩ := σ.exists_supportProperty
    ⟨_, (σ.toPreStabilityCondition.supportProperty_map_iff F g h).2 hQ⟩

/-- The pre-stability condition of `σ.map F g h` is the image of that of `σ`. -/
@[simp]
lemma toPreStabilityCondition_map :
    (σ.map F g h).toPreStabilityCondition = σ.toPreStabilityCondition.map F g h :=
  (rfl)

/-- The identity functor and the identity of `Λ` fix every stability condition. -/
@[simp]
theorem map_id : σ.map (𝟭 C) (AddEquiv.refl Λ) (by ext; simp) = σ :=
  StabilityCondition.ext (by simp) (by ext; simp)

/-- The image under the composite of two compatible pairs is the image of the image. -/
@[simp]
theorem map_map (G : D ⥤ D') [G.IsEquivalence] [G.CommShift ℤ] [G.IsTriangulated] (g' : Λ' ≃+ Λ'')
    (h' : v''.comp (TriangulatedK0.map G) = (g' : Λ' →+ Λ'').comp v') :
    (σ.map F g h).map G g' h' =
      σ.map (F ⋙ G) (g.trans g') (TriangulatedK0.comp_map_comp h h') :=
  StabilityCondition.ext (by simp) (by ext; simp)

/-- Triangulated equivalences with isomorphic values on every object, such as isomorphic functors,
are compatible with the same `g` and have the same effect on stability conditions. -/
theorem map_congr {F' : C ⥤ D} [F'.IsEquivalence] [F'.CommShift ℤ] [F'.IsTriangulated]
    (e : ∀ X : C, Nonempty (F.obj X ≅ F'.obj X)) :
    σ.map F g h = σ.map F' g (TriangulatedK0.map_congr F e ▸ h) :=
  StabilityCondition.ext (by simpa using σ.slicing.map_congr F e) (by simp)

end StabilityCondition

end TauCeti
