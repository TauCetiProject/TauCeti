/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Basic

/-!
# Functoriality of universal enveloping algebras

A homomorphism of Lie algebras induces an algebra homomorphism of their universal enveloping
algebras. This file constructs that map directly from Mathlib's universal property and proves its
characteristic equation on the canonical Lie generators, its identity and composition laws, and
its behaviour on split monomorphisms and split epimorphisms. A Lie algebra equivalence consequently
induces an algebra equivalence of universal enveloping algebras.

The split-morphism results avoid any freeness or Poincare--Birkhoff--Witt hypothesis: a chosen
one-sided inverse of a Lie homomorphism lifts to the same one-sided inverse on enveloping algebras.
In particular, the equivalence construction is available over an arbitrary commutative ring. No
Poincare--Birkhoff--Witt theorem or injectivity of the canonical Lie map is asserted here.

More generally, let `τ : R → S` be a homomorphism of commutative rings, `L` a Lie algebra over `R`
and `M` a Lie algebra over `S`. A `τ`-semilinear map `L → M` that preserves brackets induces a
homomorphism of rings `U_R(L) → U_S(M)`, semilinear for `τ`. The case of interest is the conjugation
of a complex Lie algebra with respect to a real form. Its extension to the enveloping algebra,
composed with the antipode, gives the formal adjoints of the operators of a representation with an
invariant Hermitian form.

## Main definitions

* `TauCeti.UniversalEnvelopingAlgebra.map`: the algebra homomorphism induced by a Lie algebra
  homomorphism.
* `TauCeti.UniversalEnvelopingAlgebra.mapEquiv`: the algebra equivalence induced by a Lie algebra
  equivalence.
* `UniversalEnvelopingAlgebra.mapSemilinear`: the homomorphism of rings induced by a
  semilinear map preserving brackets.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.map_ι`: the induced map agrees with the original Lie
  homomorphism on the canonical generators.
* `TauCeti.UniversalEnvelopingAlgebra.map_id` and
  `TauCeti.UniversalEnvelopingAlgebra.map_comp`: enveloping-algebra maps are functorial.
* `TauCeti.UniversalEnvelopingAlgebra.lift_comp_map`: lifting a Lie algebra map after an induced
  map is the lift of the composite.
* `TauCeti.UniversalEnvelopingAlgebra.map_surjective_of_surjective`: surjective Lie maps induce
  surjective enveloping-algebra maps.
* `UniversalEnvelopingAlgebra.map_representation_of_map_lie`: a linear map intertwining
  Lie actions along a Lie homomorphism `f` intertwines the enveloping-algebra actions along
  `map f`.
* `TauCeti.UniversalEnvelopingAlgebra.map_injective_of_leftInverse` and
  `TauCeti.UniversalEnvelopingAlgebra.map_surjective_of_rightInverse`: split morphisms remain split
  after passing to enveloping algebras.
* `UniversalEnvelopingAlgebra.mapSemilinear_unique`: the universal property of
  `mapSemilinear`.
* `UniversalEnvelopingAlgebra.mapSemilinear_toLinearMap`: on homomorphisms of Lie algebras
  it is `map`.
* `UniversalEnvelopingAlgebra.mapSemilinear_id` and
  `UniversalEnvelopingAlgebra.mapSemilinear_comp`: the identity and composition laws of
  `mapSemilinear`.
* `UniversalEnvelopingAlgebra.mapSemilinear_mem_center`: if the range of the map of Lie
  algebras spans the target, the centre is mapped into the centre.
-/

public section

namespace TauCeti.UniversalEnvelopingAlgebra

universe u v w x

variable (R : Type u) [CommRing R]
variable {L : Type v} {M : Type w} {N : Type x}
variable [LieRing L] [LieAlgebra R L]
variable [LieRing M] [LieAlgebra R M]
variable [LieRing N] [LieAlgebra R N]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The algebra homomorphism of universal enveloping algebras induced by a Lie algebra
homomorphism.

It is the unique algebra homomorphism sending the canonical generator `ι R x` to `ι R (f x)`;
`map_ι` is the corresponding computation rule and `map_unique` is the universal property in that
form. -/
noncomputable def map (f : LieHom R L M) :
    _root_.UniversalEnvelopingAlgebra R L →ₐ[R]
      _root_.UniversalEnvelopingAlgebra R M :=
  _root_.UniversalEnvelopingAlgebra.lift R
    ((_root_.UniversalEnvelopingAlgebra.ι R).comp f)

/-- An enveloping-algebra map acts on the canonical Lie generators by the original Lie
homomorphism. -/
-- `simp`-normal form is `map_ι'`, since `simp` unfolds `ι` through `ι_apply`.
theorem map_ι (f : LieHom R L M) (x : L) :
    map R f (_root_.UniversalEnvelopingAlgebra.ι R x) =
      _root_.UniversalEnvelopingAlgebra.ι R (f x) := by
  rw [map, _root_.UniversalEnvelopingAlgebra.lift_ι_apply]
  exact LieHom.comp_apply _ _ _

/-- The `simp`-normal form of `map_ι`, stated for the canonical generators as `simp` writes them:
`ι R x` unfolds to `mkAlgHom R L (TensorAlgebra.ι R x)`. -/
@[simp]
theorem map_ι' (f : LieHom R L M) (x : L) :
    map R f (_root_.UniversalEnvelopingAlgebra.mkAlgHom R L (TensorAlgebra.ι R x)) =
      _root_.UniversalEnvelopingAlgebra.mkAlgHom R M (TensorAlgebra.ι R (f x)) := by
  simpa using map_ι R f x

/-- An algebra homomorphism out of an enveloping algebra is the map induced by `f` exactly when
it sends every canonical generator to the image prescribed by `f`. -/
theorem map_unique (f : LieHom R L M)
    (g : _root_.UniversalEnvelopingAlgebra R L →ₐ[R]
      _root_.UniversalEnvelopingAlgebra R M) :
    (∀ x, g (_root_.UniversalEnvelopingAlgebra.ι R x) =
      _root_.UniversalEnvelopingAlgebra.ι R (f x)) ↔ g = map R f := by
  rw [map]
  refine Iff.trans ?_
    (_root_.UniversalEnvelopingAlgebra.lift_unique R
      ((_root_.UniversalEnvelopingAlgebra.ι R).comp f) g)
  constructor
  · intro h
    funext x
    exact h x
  · intro h x
    exact congrFun h x

/-- The identity Lie homomorphism induces the identity algebra homomorphism. -/
@[simp]
theorem map_id :
    map R (LieHom.id : LieHom R L L) =
      AlgHom.id R (_root_.UniversalEnvelopingAlgebra R L) := by
  apply _root_.UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  simp only [map_ι, LieHom.id_apply, AlgHom.coe_toLieHom, LieHom.comp_apply, AlgHom.id_apply]

/-- Composition of Lie homomorphisms becomes composition of the induced algebra homomorphisms. -/
@[simp]
theorem map_comp (f : LieHom R L M) (g : LieHom R M N) :
    map R (g.comp f) = (map R g).comp (map R f) := by
  apply _root_.UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  simp only [map_ι, LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply]

/-- Lifting a Lie algebra map `φ` after the map induced by `f` is the lift of `φ ∘ f`. -/
theorem lift_comp_map {A : Type*} [Ring A] [Algebra R A] (φ : LieHom R M A) (f : LieHom R L M) :
    (_root_.UniversalEnvelopingAlgebra.lift R φ).comp (map R f) =
      _root_.UniversalEnvelopingAlgebra.lift R (φ.comp f) := by
  apply _root_.UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  simp only [map_ι, AlgHom.coe_toLieHom, LieHom.comp_apply, AlgHom.comp_apply,
    _root_.UniversalEnvelopingAlgebra.lift_ι_apply]

/-- For Lie subalgebras `A ≤ B` of `L`, mapping `U(A)` into `U(B)` and then into `U(L)` is the map
induced by the inclusion of `A` in `L`. -/
@[simp]
theorem map_incl_comp_map_inclusion {A B : LieSubalgebra R L} (h : A ≤ B) :
    (map R B.incl).comp (map R (LieSubalgebra.inclusion h)) = map R A.incl := by
  rw [← map_comp]
  -- `B.incl ∘ inclusion h` and `A.incl` are both the coercion `A → L`
  rfl

/-- A left inverse of Lie homomorphisms induces a left inverse of the corresponding
enveloping-algebra maps. -/
theorem map_leftInverse {f : LieHom R L M} {g : LieHom R M L}
    (h : g.comp f = LieHom.id) : Function.LeftInverse (map R g) (map R f) := by
  intro a
  have hmaps : (map R g).comp (map R f) =
      AlgHom.id R (_root_.UniversalEnvelopingAlgebra R L) := by
    rw [← map_comp, h, map_id]
  exact AlgHom.congr_fun hmaps a

/-- A right inverse of Lie homomorphisms induces a right inverse of the corresponding
enveloping-algebra maps. -/
theorem map_rightInverse {f : LieHom R L M} {g : LieHom R M L}
    (h : f.comp g = LieHom.id) : Function.RightInverse (map R g) (map R f) := by
  intro a
  have hmaps : (map R f).comp (map R g) =
      AlgHom.id R (_root_.UniversalEnvelopingAlgebra R M) := by
    rw [← map_comp, h, map_id]
  exact AlgHom.congr_fun hmaps a

/-- A split monomorphism of Lie algebras induces an injective homomorphism of enveloping
algebras. -/
theorem map_injective_of_leftInverse (f : LieHom R L M) (g : LieHom R M L)
    (h : g.comp f = LieHom.id) : Function.Injective (map R f) :=
  (map_leftInverse R h).injective

/-- A surjective Lie homomorphism induces a surjective homomorphism of universal enveloping
algebras. -/
theorem map_surjective_of_surjective (f : LieHom R L M) (hf : Function.Surjective f) :
    Function.Surjective (map R f) := by
  intro y
  induction y using induction_ι R M with
  | ι y =>
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨_root_.UniversalEnvelopingAlgebra.ι R x, map_ι R f x⟩
  | algebraMap r =>
      exact ⟨algebraMap R (_root_.UniversalEnvelopingAlgebra R L) r, (map R f).commutes r⟩
  | add a b ha hb =>
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact ⟨x + y, map_add (map R f) x y⟩
  | mul a b ha hb =>
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact ⟨x * y, map_mul (map R f) x y⟩

/-- A split epimorphism of Lie algebras induces a surjective homomorphism of enveloping
algebras. -/
theorem map_surjective_of_rightInverse (f : LieHom R L M) (g : LieHom R M L)
    (h : f.comp g = LieHom.id) : Function.Surjective (map R f) :=
  map_surjective_of_surjective R f fun y ↦
    ⟨g y, by
      simpa only [LieHom.comp_apply, LieHom.id_apply] using
        DFunLike.congr_fun h y⟩

/-- A Lie algebra equivalence induces an algebra equivalence of universal enveloping algebras. -/
noncomputable def mapEquiv (e : LieEquiv R L M) :
    _root_.UniversalEnvelopingAlgebra R L ≃ₐ[R]
      _root_.UniversalEnvelopingAlgebra R M :=
  AlgEquiv.ofAlgHom (map R e.toLieHom) (map R e.symm.toLieHom)
    (by
      rw [← map_comp]
      have h : e.toLieHom.comp e.symm.toLieHom = LieHom.id := by
        apply LieHom.ext
        exact e.apply_symm_apply
      rw [h, map_id])
    (by
      rw [← map_comp]
      have h : e.symm.toLieHom.comp e.toLieHom = LieHom.id := by
        apply LieHom.ext
        exact e.symm_apply_apply
      rw [h, map_id])

/-- The algebra homomorphism underlying `mapEquiv` is the map induced by the underlying Lie
homomorphism. -/
@[simp]
theorem mapEquiv_toAlgHom (e : LieEquiv R L M) :
    (mapEquiv R e).toAlgHom = map R e.toLieHom :=
  by rw [mapEquiv, AlgEquiv.toAlgHom_ofAlgHom]

/-- The algebra equivalence induced by a bijective Lie homomorphism is the map it induces. -/
@[simp]
theorem coe_mapEquiv_ofBijective (f : LieHom R L M) (hf : Function.Bijective f) :
    ⇑(mapEquiv R (LieEquiv.ofBijective f hf)) = map R f := by
  rw [← AlgEquiv.coe_toAlgHom, mapEquiv_toAlgHom]
  -- The homomorphism underlying `LieEquiv.ofBijective f hf` is `f`, by definition.
  rfl

/-- A bijective Lie homomorphism induces a bijective homomorphism of universal enveloping
algebras. -/
theorem map_bijective_of_bijective (f : LieHom R L M) (hf : Function.Bijective f) :
    Function.Bijective (map R f) := by
  rw [← coe_mapEquiv_ofBijective R f hf]
  exact (mapEquiv R (LieEquiv.ofBijective f hf)).bijective

/-- The algebra equivalence induced by a Lie equivalence acts on canonical generators by that Lie
equivalence. -/
-- `simp`-normal form is `mapEquiv_ι'`, since `simp` unfolds `ι` through `ι_apply`.
theorem mapEquiv_ι (e : LieEquiv R L M) (x : L) :
    mapEquiv R e (_root_.UniversalEnvelopingAlgebra.ι R x) =
      _root_.UniversalEnvelopingAlgebra.ι R (e x) := by
  rw [← AlgEquiv.toAlgHom_apply, mapEquiv_toAlgHom, map_ι, LieEquiv.coe_coe]

/-- The `simp`-normal form of `mapEquiv_ι`, stated for the canonical generators as `simp` writes
them: `ι R x` unfolds to `mkAlgHom R L (TensorAlgebra.ι R x)`. -/
@[simp]
theorem mapEquiv_ι' (e : LieEquiv R L M) (x : L) :
    mapEquiv R e (_root_.UniversalEnvelopingAlgebra.mkAlgHom R L (TensorAlgebra.ι R x)) =
      _root_.UniversalEnvelopingAlgebra.mkAlgHom R M (TensorAlgebra.ι R (e x)) := by
  simpa using mapEquiv_ι R e x

/-- Passing the inverse Lie equivalence to enveloping algebras gives the inverse algebra
equivalence. -/
@[simp]
theorem mapEquiv_symm (e : LieEquiv R L M) :
    (mapEquiv R e).symm = mapEquiv R e.symm :=
  by
    apply AlgEquiv.ext
    intro a
    rw [mapEquiv, AlgEquiv.ofAlgHom_symm]
    simp only [AlgEquiv.ofAlgHom_apply, mapEquiv, LieEquiv.symm_symm]

/-- The identity Lie equivalence induces the identity algebra equivalence. -/
@[simp]
theorem mapEquiv_refl :
    mapEquiv R (LieEquiv.refl : LieEquiv R L L) = AlgEquiv.refl :=
  by
    apply AlgEquiv.coe_toAlgHom_injective
    rw [mapEquiv_toAlgHom]
    have hrefl : (LieEquiv.refl : LieEquiv R L L).toLieHom = LieHom.id := by
      apply LieHom.ext
      intro x
      rfl
    rw [hrefl, map_id, AlgEquiv.refl_toAlgHom]

/-- Composition of Lie equivalences becomes composition of the induced algebra equivalences. -/
@[simp]
theorem mapEquiv_trans (e : LieEquiv R L M) (d : LieEquiv R M N) :
    (mapEquiv R e).trans (mapEquiv R d) = mapEquiv R (e.trans d) :=
  by
    apply AlgEquiv.coe_toAlgHom_injective
    rw [mapEquiv_toAlgHom]
    have htrans : ((mapEquiv R e).trans (mapEquiv R d)).toAlgHom =
        (mapEquiv R d).toAlgHom.comp (mapEquiv R e).toAlgHom := by
      apply AlgHom.ext
      intro a
      simp only [AlgEquiv.toAlgHom_apply, AlgEquiv.trans_apply, AlgHom.comp_apply]
    rw [htrans, mapEquiv_toAlgHom, mapEquiv_toAlgHom]
    have hLie : (e.trans d).toLieHom = d.toLieHom.comp e.toLieHom := by
      apply LieHom.ext
      intro x
      simp only [LieEquiv.trans_apply, LieHom.comp_apply, LieEquiv.coe_coe]
    rw [hLie, map_comp]

section Representation

variable {R}
variable {V : Type*} {W : Type*} [AddCommGroup V] [Module R V] [LieRingModule L V]
  [LieModule R L V] [AddCommGroup W] [Module R W] [LieRingModule M W] [LieModule R M W]

/-- **Linear maps intertwining Lie actions along a Lie homomorphism intertwine the
enveloping-algebra actions.** If `T : V → W` satisfies `T ⁅x, v⁆ = ⁅f x, T v⁆` for a Lie
homomorphism `f : L → M`, then `T (u • v) = map f u • T v` for every `u ∈ U(L)`: the elements of
`U(L)` for which this holds contain the canonical Lie generators and are closed under the algebra
operations. -/
theorem _root_.UniversalEnvelopingAlgebra.map_representation_of_map_lie
    (f : LieHom R L M) (T : V →ₗ[R] W)
    (hT : ∀ (x : L) (v : V), T ⁅x, v⁆ = ⁅f x, T v⁆)
    (u : _root_.UniversalEnvelopingAlgebra R L) (v : V) :
    T (representation R L V u v) = representation R M W (map R f u) (T v) := by
  induction u using induction_ι generalizing v with
  | ι x => rw [map_ι, representation_ι_apply, representation_ι_apply, hT]
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | mul a b ha hb => simp only [map_mul, mul_apply_eq_comp, ha, hb]

/-- **Restriction along a Lie homomorphism.** If a linear map `T : W → V` from an `M`-module to an
`L`-module satisfies `T ⁅f x, w⁆ = ⁅x, T w⁆` for a Lie homomorphism `f : L → M`, then
`T (map f u • w) = u • T w` for every `u ∈ U(L)`. -/
theorem _root_.UniversalEnvelopingAlgebra.map_representation_map_of_map_lie
    (f : LieHom R L M) (T : W →ₗ[R] V)
    (hT : ∀ (x : L) (w : W), T ⁅f x, w⁆ = ⁅x, T w⁆)
    (u : _root_.UniversalEnvelopingAlgebra R L) (w : W) :
    T (representation R M W (map R f u) w) = representation R L V u (T w) := by
  let _ := LieRingModule.compLieHom W f
  have _ := LieModule.compLieHom W f
  -- `U(L)` acts on `W` through `f`, and `T` is then a map of `L`-modules.
  have h := _root_.UniversalEnvelopingAlgebra.map_representation_of_map_lie f
    (LinearMap.id : W →ₗ[R] W) (fun x w ↦ LieRingModule.compLieHom_apply W f x w) u w
  rw [LinearMap.id_apply, LinearMap.id_apply] at h
  rw [← h]
  simpa using _root_.UniversalEnvelopingAlgebra.map_representation_of_map_lie LieHom.id T hT u w

end Representation

end TauCeti.UniversalEnvelopingAlgebra

namespace UniversalEnvelopingAlgebra

open TauCeti.UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M]
variable {S : Type*} [CommRing S] {τ : R →+* S} {M' : Type*} [LieRing M'] [LieAlgebra S M']

variable (τ M') in
/-- `U_S(M')` as an algebra over `R` through `τ`. -/
private abbrev restrictAlgebra : Algebra R (UniversalEnvelopingAlgebra S M') :=
  Algebra.compHom _ τ

/-- The homomorphism of rings `U_R(L) → U_S(M')` induced by a `τ`-semilinear map `f : L → M'`
preserving brackets. -/
noncomputable def mapSemilinear (f : L →ₛₗ[τ] M') (hf : ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆) :
    UniversalEnvelopingAlgebra R L →+* UniversalEnvelopingAlgebra S M' :=
  letI := restrictAlgebra τ M'
  (UniversalEnvelopingAlgebra.lift R
    { toFun := fun x ↦ ι S (f x)
      map_add' := fun x y ↦ by simp only [map_add]
      map_smul' := fun r x ↦ by
        rw [map_smulₛₗ, map_smul, RingHom.id_apply, Algebra.compHom_smul_def]
      map_lie' := fun {x y} ↦ by simp only [hf, LieHom.map_lie] }).toRingHom

variable (f : L →ₛₗ[τ] M') (hf : ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆)

/-- The induced homomorphism is `f` on the canonical generators. -/
theorem mapSemilinear_ι (x : L) : mapSemilinear f hf (ι R x) = ι S (f x) :=
  letI := restrictAlgebra τ M'
  UniversalEnvelopingAlgebra.lift_ι_apply R _ x

/-- The `simp`-normal form of `mapSemilinear_ι`, since `simp` unfolds `ι` through `ι_apply`. -/
@[simp]
theorem mapSemilinear_mkAlgHom_ι (x : L) :
    mapSemilinear f hf (UniversalEnvelopingAlgebra.mkAlgHom R L (TensorAlgebra.ι R x)) =
      UniversalEnvelopingAlgebra.mkAlgHom S M' (TensorAlgebra.ι S (f x)) := by
  simpa using mapSemilinear_ι f hf x

@[simp]
theorem mapSemilinear_algebraMap (r : R) :
    mapSemilinear f hf (algebraMap R _ r) = algebraMap S _ (τ r) :=
  letI := restrictAlgebra τ M'
  (AlgHom.commutes _ r).trans (Algebra.compHom_algebraMap_apply _ τ r)

/-- The induced homomorphism is `τ`-semilinear. -/
@[simp]
theorem mapSemilinear_smul (r : R) (u : UniversalEnvelopingAlgebra R L) :
    mapSemilinear f hf (r • u) = τ r • mapSemilinear f hf u := by
  rw [Algebra.smul_def, map_mul, mapSemilinear_algebraMap, ← Algebra.smul_def]

/-- A homomorphism of rings out of an enveloping algebra that is `τ` on scalars is the map induced
by `f` exactly when it sends every canonical generator to the image prescribed by `f`. -/
theorem mapSemilinear_unique
    (g : UniversalEnvelopingAlgebra R L →+* UniversalEnvelopingAlgebra S M')
    (hg : ∀ r, g (algebraMap R _ r) = algebraMap S _ (τ r)) :
    (∀ x, g (ι R x) = ι S (f x)) ↔ g = mapSemilinear f hf := by
  refine ⟨fun h ↦ RingHom.ext fun u ↦ ?_, fun h x ↦ h ▸ mapSemilinear_ι f hf x⟩
  induction u using induction_ι R L with
  | algebraMap r => rw [hg, mapSemilinear_algebraMap]
  | ι x => rw [h, mapSemilinear_ι]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]

/-- The map induced by a homomorphism of Lie algebras, regarded as a semilinear map for the
identity, is `map`. -/
@[simp]
theorem mapSemilinear_toLinearMap (f : LieHom R L M) :
    mapSemilinear f.toLinearMap f.map_lie = (map R f).toRingHom :=
  ((mapSemilinear_unique _ f.map_lie (map R f).toRingHom (map R f).commutes).1 (map_ι R f)).symm

/-- The identity of a Lie algebra induces the identity of its enveloping algebra. -/
@[simp]
theorem mapSemilinear_id :
    mapSemilinear (LinearMap.id : L →ₗ[R] L) (fun _ _ ↦ rfl) =
      RingHom.id (UniversalEnvelopingAlgebra R L) :=
  ((mapSemilinear_unique _ _ _ fun r ↦ RingHom.id_apply (algebraMap R _ r)).1
    fun x ↦ by rw [RingHom.id_apply, LinearMap.id_apply]).symm

/-- Composition of semilinear maps becomes composition of the induced homomorphisms. -/
theorem mapSemilinear_comp {T : Type*} [CommRing T] {σ : S →+* T} {ω : R →+* T}
    [RingHomCompTriple τ σ ω] {N' : Type*} [LieRing N'] [LieAlgebra T N'] (g : M' →ₛₗ[σ] N')
    (hg : ∀ x y, g ⁅x, y⁆ = ⁅g x, g y⁆) :
    mapSemilinear (g.comp f) (fun x y ↦ by simp only [LinearMap.comp_apply, hf, hg]) =
      (mapSemilinear g hg).comp (mapSemilinear f hf) := by
  refine ((mapSemilinear_unique _ _ _ fun r ↦ ?_).1 fun x ↦ ?_).symm
  · rw [RingHom.comp_apply, mapSemilinear_algebraMap, mapSemilinear_algebraMap,
      RingHomCompTriple.comp_apply (σ₁₂ := τ) (σ₂₃ := σ)]
  · rw [RingHom.comp_apply, mapSemilinear_ι, mapSemilinear_ι, LinearMap.comp_apply]

/-- A semilinear map of Lie algebras whose range spans the target maps the centre of the enveloping
algebra into the centre. -/
theorem mapSemilinear_mem_center (hs : Submodule.span S (Set.range f) = ⊤)
    {z : UniversalEnvelopingAlgebra R L}
    (hz : z ∈ Subalgebra.center R (UniversalEnvelopingAlgebra R L)) :
    mapSemilinear f hf z ∈ Subalgebra.center S (UniversalEnvelopingAlgebra S M') := by
  rw [mem_center_iff_forall_lie_ι]
  intro y
  induction hs.symm ▸ Submodule.mem_top (x := y) using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x, rfl⟩ := h
    rw [← mapSemilinear_ι f hf, ← commute_iff_lie_eq]
    have h : Commute z (ι R x) := (Subalgebra.mem_center_iff.1 hz (ι R x)).symm
    exact h.map (mapSemilinear f hf)
  | zero => rw [map_zero, lie_zero]
  | add _ _ _ _ h h' => rw [map_add, lie_add, h, h', add_zero]
  | smul s _ _ h => rw [map_smul, lie_smul, h, smul_zero]

end UniversalEnvelopingAlgebra
