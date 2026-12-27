/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Algebras
public import TauCeti.AlgebraicTopology.Quasicategory.LeftTensored

/-!
# Left module objects in a left-tensored quasicategory

For a left-tensored quasicategory `q : M^⊗ ⟶ N(LM^⊗)`, the quasicategory `LMod(M)` is the
complex of algebras over the operad `LM`: its vertices are the inert-preserving sections of `q`.
The restriction to the algebra color gives an inner fibration `LMod(M) ⟶ Alg(C)`, where `C^⊗`
is the pullback of `M^⊗` along the inclusion of `N(Assoc^⊗)`. Its fibre over an associative
algebra `A` is the quasicategory of left `A`-module objects `LMod_A(M)`. Evaluation at the
module color gives the forgetful functor to the module fibre of `q`.

Maps over `LM` preserving inert edges act on module objects and their algebra restrictions.
In particular a monoidal quasicategory left-tensored over itself has a regular left module for
each algebra, obtained by pulling back the algebra along the forgetful map `LM ⟶ Assoc`.

## References

* J. Lurie, *Higher Algebra*, Definitions 4.2.1.12 and 4.2.1.13.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TauCeti Opposite Simplicial

universe u

namespace SSet.InfinityOperad

variable {M N C D : SSet.{u}} (q : M ⟶ nerve LM.{u})

/-- The quasicategory `LMod(M)` of left module objects with varying algebra in a left-tensored
quasicategory. These are the algebras over `LM`. -/
abbrev leftModules : (coherentSections q : SSet).Subcomplex :=
  algebras.{u} (nerveMap LM.toFinPointed.{u}) q

variable {q} in
/-- A section belongs to `LMod(M)` exactly when it carries inert edges to coCartesian edges. -/
@[simp]
lemma mem_leftModules_obj₀_iff [InnerFibration q] (s : (coherentSections q : SSet) _⦋0⦌) :
    s ∈ (leftModules q).obj (op ⦋0⦌) ↔
      ∀ ⦃x y : (nerve LM.{u}) _⦋0⦌⦄ (e : Edge x y),
        FinPointed.inert (e.map (nerveMap LM.toFinPointed.{u})).edge.hom →
          (e.map (ihomOver.obj₀Equiv s).val).IsCoCartesian q := by
  exact mem_algebras_obj₀_iff_of_inert _ q (fun {x y} e h ↦ LM.isCoCartesian_of_inert e h) s

namespace leftModules

/-- The forgetful functor `LMod(M) ⟶ M_m` evaluating a left module object at the module color. -/
noncomputable def forget : (leftModules q : SSet) ⟶ LeftTensoredQuasicategory.moduleFiber q :=
  functorsOver.evalVertex.{u} (nerveMap LM.toFinPointed.{u}) (𝟙 _) q LM.Color.m.vertex
    (fiber.basePoint (x := LM.Color.m.vertex) (𝟙 _) rfl)

variable {q} in
/-- The underlying module object is the value of its section at the module color. -/
@[simp]
lemma coe_forget_app (a : (leftModules q : SSet) _⦋0⦌) :
    dsimp% ((forget q).app _ a).val = (functorsOver.obj₀Equiv a).hom.app _ LM.Color.m.vertex :=
  functorsOver.coe_evalVertex_basePoint_app _ a

/-- The forgetful functor on a family of modules is evaluation of the uncurried family. -/
@[reassoc]
lemma forget_ι : forget q ≫ (fiber q LM.Color.m.vertex).ι =
    lift (const LM.Color.m.vertex) (𝟙 _) ≫ (ihomOver.homEquiv (leftModules q).ι).val :=
  functorsOver.evalVertex_basePoint_ι _

/-- When `q` is an isomorphism onto `N(LM^⊗)`, the complex `LMod(M)` of left module objects is
terminal. -/
noncomputable def isTerminalOfIsIso [IsIso q] : IsTerminal (leftModules q : SSet) :=
  functorsOver.isTerminalOfIsIso.{u} (p := 𝟙 (nerve LM.{u})) (q := nerveMap LM.toFinPointed.{u})
    (p' := q) (fun {x y} e he _ ↦ by simpa using he)

variable {q} in
/-- Postcomposition with an inert-preserving map of left-tensored quasicategories acts on
left module objects with varying algebra. -/
def map {q' : N ⟶ nerve LM.{u}} (F : HomOver.{u} (nerveMap LM.toFinPointed.{u}) q q') :
    (leftModules q : SSet) ⟶ leftModules q' :=
  functorsOver.map (p := 𝟙 _) F

variable {q} in
/-- On vertices, the map of left module complexes composes the section of a module object with the
map of left-tensored quasicategories. -/
@[simp]
lemma obj₀Equiv_map_app {q' : N ⟶ nerve LM.{u}}
    (F : HomOver.{u} (nerveMap LM.toFinPointed.{u}) q q') (a : (leftModules q : SSet) _⦋0⦌) :
    dsimp% functorsOver.obj₀Equiv ((map F).app _ a) = (functorsOver.obj₀Equiv a).comp F :=
  functorsOver.obj₀Equiv_map_app F a

/-- The identity induces the identity on left module objects. -/
@[simp]
lemma map_id : map (HomOver.id.{u} (nerveMap LM.toFinPointed.{u}) q) = 𝟙 _ :=
  functorsOver.map_id

variable {q} in
/-- A composite induces the composite of the maps on left module objects. -/
@[reassoc]
lemma map_comp {P : SSet.{u}} {q' : N ⟶ nerve LM.{u}} {q'' : P ⟶ nerve LM.{u}}
    (F : HomOver.{u} (nerveMap LM.toFinPointed.{u}) q q')
    (G : HomOver.{u} (nerveMap LM.toFinPointed.{u}) q' q'') :
    map (F.comp G) = map F ≫ map G :=
  functorsOver.map_comp F G

variable {q} in
/-- The map of left module complexes commutes with evaluation at the module color. -/
@[reassoc]
lemma map_forget {q' : N ⟶ nerve LM.{u}} (F : HomOver.{u} (nerveMap LM.toFinPointed.{u}) q q') :
    map F ≫ forget q' = forget q ≫ F.fiberMap LM.Color.m.vertex :=
  functorsOver.map_evalVertex F _ _

variable {q} {p : C ⟶ nerve Assoc.{u}} {t : C ⟶ M}
  (sq : IsPullback t p q (nerveMap Assoc.toLM.{u}))

section Restriction

variable [InnerFibration q]

/-- The map `LMod(M) ⟶ Alg(C)` forgetting the module, by restriction along the algebra-color
inclusion and lifting through the pullback square. -/
noncomputable def restrict : (leftModules q : SSet) ⟶ assocAlgebras p :=
  algebras.restrictToPullback Assoc.toLMOperadHom Assoc.toLMOperadHom_hom sq

/-- On vertices, restricting a left module object is restriction of its section to `Assoc`. -/
lemma obj₀Equiv_restrict_app_hom_comp (a : (leftModules q : SSet) _⦋0⦌) :
    (functorsOver.obj₀Equiv ((restrict sq).app _ a)).hom ≫ t =
      nerveMap Assoc.toLM.{u} ≫ (functorsOver.obj₀Equiv a).hom :=
  algebras.obj₀Equiv_restrictToPullback_app_hom_comp _ Assoc.toLMOperadHom_hom sq a

/-- Forgetting the module, `LMod(M) ⟶ Alg(C)`, is an inner fibration. -/
instance innerFibration_restrict : InnerFibration (restrict sq) := by
  -- The inclusion of `N(Assoc)` is a monomorphism, split by the map forgetting colors.
  have : Mono (nerveMap Assoc.toLM.{u}) := mono_of_mono_fac
    (f := nerveMap LM.toAssoc.{u}) (h := 𝟙 _) (by
      rw [← Functor.nerveMap_comp, Assoc.toLM_comp_toAssoc, nerveMap_id])
  exact algebras.innerFibration_restrictToPullback _ Assoc.toLMOperadHom_hom sq

/-- The restriction of a parameterized family of modules projects to the family restricted to the
algebra color. -/
lemma homEquiv_comp_restrict_ι_comp {P : SSet.{u}} (φ : P ⟶ leftModules q) :
    (ihomOver.homEquiv (φ ≫ restrict sq ≫ (assocAlgebras p).ι)).val ≫ t =
      nerveMap Assoc.toLM.{u} ▷ P ≫ (ihomOver.homEquiv (φ ≫ (leftModules q).ι)).val :=
  algebras.homEquiv_comp_restrictToPullback_ι_comp _ Assoc.toLMOperadHom_hom sq φ

/-- The universal family of restricted modules projects to the original family restricted
to the algebra color. -/
lemma homEquiv_restrict_ι_comp :
    (ihomOver.homEquiv (restrict sq ≫ (assocAlgebras p).ι)).val ≫ t =
      nerveMap Assoc.toLM.{u} ▷ _ ≫ (ihomOver.homEquiv (leftModules q).ι).val :=
  algebras.homEquiv_restrictToPullback_ι_comp _ Assoc.toLMOperadHom_hom sq

end Restriction

/-! ### Functoriality -/

variable [CoCartesianFibration q]

/-- Under the pullback comparison, forgetting the module restricts the section to `Assoc`. -/
@[reassoc (attr := simp)]
lemma restrict_comp_isoOfIsPullback_hom :
    restrict sq ≫ (algebras.isoOfIsPullback _ Assoc.toLMOperadHom_hom sq).hom =
      algebras.restrict q Assoc.toLMOperadHom Assoc.toLMOperadHom_hom :=
  algebras.restrictToPullback_comp_isoOfIsPullback_hom _ Assoc.toLMOperadHom_hom sq

variable {q' : N ⟶ nerve LM.{u}} {p' : D ⟶ nerve Assoc.{u}} {t' : D ⟶ N}
  (sq' : IsPullback t' p' q' (nerveMap Assoc.toLM.{u}))

section

variable [InnerFibration q']

/-- The map on associative algebra objects induced by an inert-preserving map of left-tensored
quasicategories. It is postcomposition on relative algebras, transported along the comparison
with the algebra-color restriction of the source and the lift to that of the target. -/
noncomputable def mapAssoc (F : HomOver.{u} (nerveMap LM.toFinPointed.{u}) q q') :
    (assocAlgebras p : SSet) ⟶ assocAlgebras p' :=
  (algebras.isoOfIsPullback _ Assoc.toLMOperadHom_hom sq).hom ≫
    functorsOver.map F ≫ algebras.ofIsPullback _ Assoc.toLMOperadHom_hom sq'

/-- On vertices, the map on associative algebras projects to the composite of the section of the
algebra with the map of left-tensored quasicategories. -/
lemma obj₀Equiv_mapAssoc_app_hom_comp (F : HomOver.{u} (nerveMap LM.toFinPointed.{u}) q q')
    (A : (assocAlgebras p : SSet) _⦋0⦌) :
    (functorsOver.obj₀Equiv ((mapAssoc sq sq' F).app _ A)).hom ≫ t' =
      (functorsOver.obj₀Equiv A).hom ≫ t ≫ F.hom := by
  rw [mapAssoc, NatTrans.comp_app_apply, NatTrans.comp_app_apply,
    algebras.obj₀Equiv_ofIsPullback_app_hom_comp, functorsOver.obj₀Equiv_map_app,
    HomOver.comp_hom, algebras.obj₀Equiv_isoOfIsPullback_hom_app_hom, Category.assoc]

/-- The universal family of associative algebras, mapped along `F`, projects to the composite of
the original family with `F`. -/
lemma homEquiv_mapAssoc_ι_comp (F : HomOver.{u} (nerveMap LM.toFinPointed.{u}) q q') :
    (ihomOver.homEquiv (mapAssoc sq sq' F ≫ (assocAlgebras p').ι)).val ≫ t' =
      (ihomOver.homEquiv (assocAlgebras p).ι).val ≫ t ≫ F.hom := by
  rw [mapAssoc, Category.assoc, Category.assoc, ← Category.assoc,
    algebras.homEquiv_comp_ofIsPullback_ι_coe_comp, Category.assoc,
    functorsOver.homEquiv_comp_map_ι, algebras.homEquiv_isoOfIsPullback_hom_ι, Category.assoc]

/-- Postcomposition on left module objects commutes with restriction to the algebra color. -/
@[reassoc]
lemma map_restrict (F : HomOver.{u} (nerveMap LM.toFinPointed.{u}) q q') :
    map F ≫ restrict sq' = restrict sq ≫ mapAssoc sq sq' F := by
  rw [mapAssoc, restrict_comp_isoOfIsPullback_hom_assoc, restrict,
    algebras.restrictToPullback_def, map, algebras.map_restrict_assoc]

end

/-- When the target is also a coCartesian fibration, the map on associative algebras is
postcomposition on the relative algebra complexes, under the comparisons on both sides. -/
@[reassoc (attr := simp)]
lemma mapAssoc_comp_isoOfIsPullback_hom [CoCartesianFibration q']
    (F : HomOver.{u} (nerveMap LM.toFinPointed.{u}) q q') :
    mapAssoc sq sq' F ≫ (algebras.isoOfIsPullback _ Assoc.toLMOperadHom_hom sq').hom =
      (algebras.isoOfIsPullback _ Assoc.toLMOperadHom_hom sq).hom ≫ functorsOver.map F := by
  simp [mapAssoc, ← algebras.isoOfIsPullback_inv]

/-- The identity induces the identity on associative algebras. -/
@[simp]
lemma mapAssoc_id : mapAssoc sq sq (HomOver.id.{u} (nerveMap LM.toFinPointed.{u}) q) = 𝟙 _ := by
  simp [mapAssoc, ← algebras.isoOfIsPullback_inv]

/-- A composite induces the composite of the maps on associative algebras. -/
lemma mapAssoc_comp [CoCartesianFibration q'] {P E : SSet.{u}} {q'' : P ⟶ nerve LM.{u}}
    [InnerFibration q''] {p'' : E ⟶ nerve Assoc.{u}} {t'' : E ⟶ P}
    (sq'' : IsPullback t'' p'' q'' (nerveMap Assoc.toLM.{u}))
    (F : HomOver.{u} (nerveMap LM.toFinPointed.{u}) q q')
    (G : HomOver.{u} (nerveMap LM.toFinPointed.{u}) q' q'') :
    mapAssoc sq sq'' (F.comp G) = mapAssoc sq sq' F ≫ mapAssoc sq' sq'' G := by
  rw [mapAssoc, functorsOver.map_comp, mapAssoc.eq_def sq' sq'',
    mapAssoc_comp_isoOfIsPullback_hom_assoc, Category.assoc]

end leftModules

variable {q} {p : C ⟶ nerve Assoc.{u}} {t : C ⟶ M}
  (sq : IsPullback t p q (nerveMap Assoc.toLM.{u}))

section

variable [InnerFibration q]

/-- The quasicategory `LMod_A(M)` of left modules over an associative algebra `A`, the fibre
of `LMod(M) ⟶ Alg(C)` at `A`. -/
noncomputable abbrev leftModuleObjects (A : (assocAlgebras p : SSet) _⦋0⦌) :
    (leftModules q : SSet).Subcomplex := fiber (leftModules.restrict sq) A

/-- A module object belongs to the fibre at `A` exactly when its algebra restriction is `A`. -/
@[simp]
lemma mem_leftModuleObjects_obj₀_iff (A : (assocAlgebras p : SSet) _⦋0⦌)
    (s : (leftModules q : SSet) _⦋0⦌) :
    s ∈ (leftModuleObjects sq A).obj (op ⦋0⦌) ↔ (leftModules.restrict sq).app _ s = A := by
  constructor
  · intro h
    exact fiber.app_coe_obj₀ _ ⟨s, h⟩
  · intro h
    exact mem_fiber_of_app_eq_map _ _ _ (𝟙 _) (by simpa using h)

end

namespace leftModuleObjects

section

variable [InnerFibration q]

/-- The forgetful functor from left modules over `A` to the underlying module quasicategory. -/
noncomputable def forget (A : (assocAlgebras p : SSet) _⦋0⦌) :
    (leftModuleObjects sq A : SSet) ⟶ LeftTensoredQuasicategory.moduleFiber q :=
  (leftModuleObjects sq A).ι ≫ leftModules.forget q

/-- Forgetting the left `A`-module structure evaluates its section at `m`. -/
@[reassoc]
lemma forget_def (A : (assocAlgebras p : SSet) _⦋0⦌) :
    forget sq A = (leftModuleObjects sq A).ι ≫ leftModules.forget q :=
  (rfl)

/-- The underlying object of a left `A`-module is the value of its section at the module color. -/
@[simp]
lemma coe_forget_app (A : (assocAlgebras p : SSet) _⦋0⦌)
    (a : (leftModuleObjects sq A : SSet) _⦋0⦌) :
    dsimp% ((forget sq A).app _ a).val =
      (functorsOver.obj₀Equiv a.val).hom.app _ LM.Color.m.vertex := by
  rw [forget_def, NatTrans.comp_app_apply]
  -- The fibre inclusion sends a simplex to its underlying simplex.
  exact leftModules.coe_forget_app a.val

end

variable [CoCartesianFibration q] {q' : N ⟶ nerve LM.{u}} {p' : D ⟶ nerve Assoc.{u}} {t' : D ⟶ N}
  (sq' : IsPullback t' p' q' (nerveMap Assoc.toLM.{u}))

section

variable [InnerFibration q']

/-- An inert-preserving map of left-tensored quasicategories sends modules over `A` to modules
over the image of `A`. -/
noncomputable def map (F : HomOver.{u} (nerveMap LM.toFinPointed.{u}) q q')
    (A : (assocAlgebras p : SSet) _⦋0⦌) :
    (leftModuleObjects sq A : SSet) ⟶
      leftModuleObjects sq' ((leftModules.mapAssoc sq sq' F).app _ A) :=
  fiber.lift ((leftModuleObjects sq A).ι ≫ leftModules.map F) (leftModules.restrict sq') _ (by
    rw [Category.assoc, leftModules.map_restrict, fiber.ι_comp_assoc, const_comp])

/-- On the total module complexes the fibre map is postcomposition. -/
@[reassoc (attr := simp)]
lemma map_ι (F : HomOver.{u} (nerveMap LM.toFinPointed.{u}) q q')
    (A : (assocAlgebras p : SSet) _⦋0⦌) :
    dsimp% map sq sq' F A ≫ (leftModuleObjects sq' ((leftModules.mapAssoc sq sq' F).app _ A)).ι =
      (leftModuleObjects sq A).ι ≫ leftModules.map F :=
  fiber.lift_ι _ _ _ _

/-- The forgetful functor on fixed-algebra modules intertwines the map of modules with the map
of module-color fibres. -/
@[reassoc]
lemma map_forget (F : HomOver.{u} (nerveMap LM.toFinPointed.{u}) q q')
    (A : (assocAlgebras p : SSet) _⦋0⦌) :
    map sq sq' F A ≫ forget sq' ((leftModules.mapAssoc sq sq' F).app _ A) =
      forget sq A ≫ F.fiberMap LM.Color.m.vertex := by
  rw [forget_def, map_ι_assoc, forget_def, Category.assoc]
  exact congrArg ((leftModuleObjects sq A).ι ≫ ·) (leftModules.map_forget F)

end

/-- The map on fixed-algebra modules induced by the identity is the identity after identifying
the image of the algebra with the original algebra. -/
lemma map_id (A : (assocAlgebras p : SSet) _⦋0⦌) :
    map sq sq (HomOver.id.{u} (nerveMap LM.toFinPointed.{u}) q) A ≫
      (Subcomplex.eqToIso (by rw [leftModules.mapAssoc_id]; rfl)).hom =
        𝟙 (leftModuleObjects sq A : SSet) := by
  rw [← cancel_mono (leftModuleObjects sq A).ι]
  simp only [Subfunctor.toFunctor_obj, Category.assoc, Subcomplex.eqToIso_hom,
    Subcomplex.homOfLE_ι, map_ι,
    leftModules.map_id, Category.comp_id, Category.id_comp]

/-- A composite induces the composite on fixed-algebra modules, under the equality of the
images of the algebra given by functoriality. -/
lemma map_comp [CoCartesianFibration q'] {P E : SSet.{u}} {q'' : P ⟶ nerve LM.{u}}
    [InnerFibration q''] {p'' : E ⟶ nerve Assoc.{u}} {t'' : E ⟶ P}
    (sq'' : IsPullback t'' p'' q'' (nerveMap Assoc.toLM.{u}))
    (F : HomOver.{u} (nerveMap LM.toFinPointed.{u}) q q')
    (G : HomOver.{u} (nerveMap LM.toFinPointed.{u}) q' q'')
    (A : (assocAlgebras p : SSet) _⦋0⦌) :
    map sq sq'' (F.comp G) A ≫ (Subcomplex.eqToIso (by
      rw [leftModules.mapAssoc_comp sq sq' sq'', NatTrans.comp_app_apply])).hom =
        map sq sq' F A ≫ map sq' sq'' G ((leftModules.mapAssoc sq sq' F).app _ A) := by
  rw [← cancel_mono (leftModuleObjects sq'' _).ι]
  simp only [Subfunctor.toFunctor_obj, Category.assoc, Subcomplex.eqToIso_hom,
    Subcomplex.homOfLE_ι, map_ι, map_ι_assoc,
    leftModules.map_comp]

end leftModuleObjects

/-! ### The regular left module of an associative algebra -/

namespace leftModules

variable {p : C ⟶ nerve Assoc.{u}} {q : M ⟶ nerve LM.{u}} {t : M ⟶ C}
  (sq : IsPullback t q p (nerveMap LM.toAssoc.{u}))

variable [InnerFibration p] in
/-- Pulling an algebra back along `LM ⟶ Assoc` gives its regular left module, with the same
underlying object in the algebra and module colors. -/
noncomputable def regularSection : (assocAlgebras p : SSet) ⟶ leftModules q :=
  algebras.restrictToPullback LM.toAssocOperadHom LM.toAssocOperadHom_hom sq

/-- Under the pullback comparison, the regular module is restriction along `LM ⟶ Assoc`. -/
@[reassoc (attr := simp)]
lemma regularSection_comp_isoOfIsPullback_hom [CoCartesianFibration p] :
    regularSection sq ≫ (algebras.isoOfIsPullback _ LM.toAssocOperadHom_hom sq).hom =
      algebras.restrict p LM.toAssocOperadHom LM.toAssocOperadHom_hom :=
  algebras.restrictToPullback_comp_isoOfIsPullback_hom _ LM.toAssocOperadHom_hom sq

variable [InnerFibration p]

/-- The section of the regular left module projects to the algebra precomposed with the
forgetful map of operads. -/
lemma obj₀Equiv_regularSection_app_hom_comp (A : (assocAlgebras p : SSet) _⦋0⦌) :
    (functorsOver.obj₀Equiv ((regularSection sq).app _ A)).hom ≫ t =
      nerveMap LM.toAssoc.{u} ≫ (functorsOver.obj₀Equiv A).hom :=
  algebras.obj₀Equiv_restrictToPullback_app_hom_comp _ LM.toAssocOperadHom_hom sq A

/-- The family of regular modules projects to the family of algebras precomposed with the
forgetful map of operads. -/
lemma homEquiv_regularSection_ι_comp :
    (ihomOver.homEquiv (regularSection sq ≫ (leftModules q).ι)).val ≫ t =
      nerveMap LM.toAssoc.{u} ▷ _ ≫ (ihomOver.homEquiv (assocAlgebras p).ι).val :=
  algebras.homEquiv_restrictToPullback_ι_comp _ LM.toAssocOperadHom_hom sq

/-- Taking the regular module is a section of restriction to the algebra color. -/
@[simp]
lemma regularSection_restrict :
    letI := InnerFibration.of_isPullback sq
    regularSection sq ≫ restrict (MonoidalQuasicategory.isPullback_selfAlgebraInclusion sq) =
      𝟙 _ := by
  let := InnerFibration.of_isPullback sq
  rw [← cancel_mono (assocAlgebras p).ι]
  apply ihomOver.homEquiv.injective
  apply Subtype.ext
  -- Restricting along `Assoc ⟶ LM ⟶ Assoc` is restricting along the identity.
  have hid : nerveMap Assoc.toLM.{u} ≫ nerveMap LM.toAssoc.{u} = 𝟙 _ := by
    rw [← Functor.nerveMap_comp, Assoc.toLM_comp_toAssoc, nerveMap_id]
  rw [Category.assoc, Category.id_comp]
  calc
    _ = (ihomOver.homEquiv (regularSection sq ≫
          restrict (MonoidalQuasicategory.isPullback_selfAlgebraInclusion sq) ≫
            (assocAlgebras p).ι)).val ≫ MonoidalQuasicategory.selfAlgebraInclusion sq ≫ t := by
      rw [MonoidalQuasicategory.selfAlgebraInclusion_comp_t]
      exact (Category.comp_id _).symm
    _ = nerveMap Assoc.toLM.{u} ▷ _ ≫
          (ihomOver.homEquiv (regularSection sq ≫ (leftModules q).ι)).val ≫ t := by
      rw [← Category.assoc, homEquiv_comp_restrict_ι_comp, Category.assoc]
    _ = (nerveMap Assoc.toLM.{u} ≫ nerveMap LM.toAssoc.{u}) ▷ _ ≫
          (ihomOver.homEquiv (assocAlgebras p).ι).val := by
      rw [homEquiv_regularSection_ι_comp, comp_whiskerRight_assoc]
    _ = _ := by rw [hid, id_whiskerRight, Category.id_comp]

/-- The algebra of the regular module of `A` is `A` itself. -/
@[simp]
lemma restrict_regularSection_app (A : (assocAlgebras p : SSet) _⦋0⦌) :
    letI := InnerFibration.of_isPullback sq
    dsimp% (restrict (MonoidalQuasicategory.isPullback_selfAlgebraInclusion sq)).app _
      ((regularSection sq).app _ A) = A := by
  let := InnerFibration.of_isPullback sq
  rw [← NatTrans.comp_app_apply, regularSection_restrict, NatTrans.id_app, id_apply]

end leftModules

namespace leftModuleObjects

variable {p : C ⟶ nerve Assoc.{u}} {q : M ⟶ nerve LM.{u}} {t : M ⟶ C}
  (sq : IsPullback t q p (nerveMap LM.toAssoc.{u})) [InnerFibration p]

/-- An associative algebra, viewed as a left module over itself in the monoidal quasicategory
left-tensored over itself. -/
noncomputable def regular (A : (assocAlgebras p : SSet) _⦋0⦌) :
    letI := InnerFibration.of_isPullback sq
    (leftModuleObjects (MonoidalQuasicategory.isPullback_selfAlgebraInclusion sq) A : SSet) _⦋0⦌ :=
  letI := InnerFibration.of_isPullback sq
  fiber.basePoint _ (leftModules.restrict_regularSection_app sq A)

/-- The image of the regular module in the total module complex is the section obtained by
pulling the algebra back along `LM ⟶ Assoc`. -/
@[simp]
lemma coe_regular (A : (assocAlgebras p : SSet) _⦋0⦌) :
    letI := InnerFibration.of_isPullback sq
    (regular sq A).val = (leftModules.regularSection sq).app _ A :=
  fiber.coe_basePoint _ _

/-- Under the identification of the module fibre with the underlying monoidal quasicategory,
the object underlying the regular module is the object underlying the algebra. -/
@[simp]
lemma forget_regular (A : (assocAlgebras p : SSet) _⦋0⦌) :
    letI := InnerFibration.of_isPullback sq
    dsimp% (MonoidalQuasicategory.moduleFiberIsoOfIsPullback sq).hom.app _
      ((forget (MonoidalQuasicategory.isPullback_selfAlgebraInclusion sq) A).app _ (regular sq A)) =
      (assocAlgebras.forget p).app _ A := by
  have := InnerFibration.of_isPullback sq
  apply Subtype.ext
  rw [MonoidalQuasicategory.coe_moduleFiberIsoOfIsPullback_hom_app, coe_forget_app, coe_regular,
    ← NatTrans.comp_app_apply, leftModules.obj₀Equiv_regularSection_app_hom_comp,
    NatTrans.comp_app_apply, nerveMap_app_nerveEquiv_symm, LM.toAssoc_obj,
    assocAlgebras.coe_forget_app]

end leftModuleObjects

end SSet.InfinityOperad
