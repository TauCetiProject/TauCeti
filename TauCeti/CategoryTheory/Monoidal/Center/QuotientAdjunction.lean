/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu, The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Bimod
public import TauCeti.CategoryTheory.Monoidal.Center.Abelian
public import TauCeti.CategoryTheory.Monoidal.Center.AdjunctionAlgebra
public import TauCeti.CategoryTheory.Monoidal.CommMon

/-!
# The quotient-induced central algebra comparison

This file formalizes the comparison in Ostrik--Utiralova, Theorem 5.13 and the dimension step in
Corollary 5.14.  An algebra quotient of the forgotten commutative central algebra is not assumed
to be central.  Its multiplication equation and the naturality of the half-braiding imply the
centrality identity needed to map the supplied central tensor action to the regular bimodule.
The map is then transposed through a supplied monoidal adjunction.  Simplicity makes the transpose
monic, and exact positive dimension additivity upgrades it to an isomorphism when the two supplied
Lagrangian square identities agree.

The construction follows V. Ostrik and A. Utiralova, *A non-semisimple Witt class*,
arXiv:2602.10519v2, Proposition 5.6(2), Theorem 5.13, Corollary 5.14 and Remark 5.15, printed
pages 25 and 27--28.  The simple exact quotient supplier is the characteristic-independent
theorem of K. Coulembier, M. Stroiński and T. Zorman, arXiv:2501.06629, Theorem 7.1.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonObj

universe v u

namespace CategoryTheory.Center.QuotientAdjunction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

local instance bimodForgetFaithful {R S : Mon C} :
    (Bimod.forget R : Bimod R S ⥤ C).Faithful where
  map_injective h := Bimod.hom_ext _ _ h

local instance bimodHomIsIso {R S : Mon C} {P Q : Bimod R S}
    (f : P ⟶ Q) [IsIso f] : IsIso f.hom := by
  refine ⟨⟨(inv f).hom, ?_, ?_⟩⟩
  · have h := congrArg Bimod.Hom.hom (IsIso.hom_inv_id f)
    change f.hom ≫ (inv f).hom = 𝟙 P.X at h
    exact h
  · have h := congrArg Bimod.Hom.hom (IsIso.inv_hom_id_assoc f (𝟙 Q))
    change (inv f).hom ≫ f.hom ≫ 𝟙 Q.X = 𝟙 Q.X at h
    simpa only [Category.comp_id] using h

/-- The quotient of the forgotten central algebra satisfies the centrality equation needed for
its action on the regular quotient bimodule.  Centrality of the quotient itself is not assumed. -/
theorem quotient_centrality {A D : Mon C} (c : HalfBraiding A.X)
    (hc : (c.β A.X).hom ≫ μ[A.X] = μ[A.X]) (q : A ⟶ D) [Epi (A.X ◁ q.hom)] :
    (c.β D.X).hom ≫ D.X ◁ q.hom ≫ μ[D.X] = q.hom ▷ D.X ≫ μ[D.X] := by
  apply (cancel_epi (A.X ◁ q.hom)).mp
  rw [c.naturality_assoc, whisker_exchange_assoc, ← tensorHom_def_assoc,
    ← IsMonHom.mul_hom q.hom, reassoc_of% hc]

/-- Inverse-crossing form of `quotient_centrality`. -/
theorem quotient_centrality_inv {A D : Mon C} (c : HalfBraiding A.X)
    (hc : (c.β A.X).hom ≫ μ[A.X] = μ[A.X]) (q : A ⟶ D) [Epi (A.X ◁ q.hom)] :
    (c.β D.X).inv ≫ q.hom ▷ D.X ≫ μ[D.X] = D.X ◁ q.hom ≫ μ[D.X] := by
  rw [← quotient_centrality c hc q, Iso.inv_hom_id_assoc]

section CentralAlgebra

attribute [local implicit_reducible] Functor.mapMon

/-- Multiplication of the forgotten monoid is the underlying multiplication in the centre. -/
theorem forget_mapMon_mul (L : CommMon (Center C)) :
    μ[((forget C).mapMon.obj L.toMon).X] = μ[L.X].f := by
  rw [Functor.obj.μ_def, Center.forget_μ, Center.forget_map]
  exact Category.id_comp _

/-- The multiplication of a commutative algebra in the centre is compatible with its own
half-braiding after forgetting to the ambient category. -/
theorem commMon_halfBraiding_mul (L : CommMon (Center C)) :
    (L.X.2.β ((forget C).mapMon.obj L.toMon).X).hom ≫
      μ[((forget C).mapMon.obj L.toMon).X] = μ[((forget C).mapMon.obj L.toMon).X] := by
  rw [forget_mapMon_mul]
  exact congrArg Center.Hom.f (IsCommMonObj.mul_comm (X := L.X))

/-- Centrality forced by an epic algebra quotient of the actual forgotten central algebra. -/
theorem commMon_quotient_centrality {L : CommMon (Center C)} {D : Mon C}
    (q : (forget C).mapMon.obj L.toMon ⟶ D)
    [Epi (((forget C).mapMon.obj L.toMon).X ◁ q.hom)] :
    (L.X.2.β D.X).hom ≫ D.X ◁ q.hom ≫ μ[D.X] = q.hom ▷ D.X ≫ μ[D.X] :=
  quotient_centrality L.X.2 (commMon_halfBraiding_mul L) q

/-- Inverse-crossing form of `commMon_quotient_centrality`. -/
theorem commMon_quotient_centrality_inv {L : CommMon (Center C)} {D : Mon C}
    (q : (forget C).mapMon.obj L.toMon ⟶ D)
    [Epi (((forget C).mapMon.obj L.toMon).X ◁ q.hom)] :
    (L.X.2.β D.X).inv ≫ q.hom ▷ D.X ≫ μ[D.X] = D.X ◁ q.hom ≫ μ[D.X] :=
  quotient_centrality_inv L.X.2 (commMon_halfBraiding_mul L) q

end CentralAlgebra

/-- The supplied value of the central tensor action on `A`.  Its carrier is identified with
`A ⊗ D`; the two equations are precisely the standard inverse-half-braiding left action and
the multiplication right action. -/
structure ActionObject (A D : Mon C) (c : HalfBraiding A.X) where
  /-- The supplied `D`-`D` bimodule. -/
  obj : Bimod D D
  /-- Identification of its carrier with the right-free object `A ⊗ D`. -/
  carrierIso : obj.X ≅ A.X ⊗ D.X
  /-- Formula for the left action, moving `D` past `A` with the inverse half-braiding. -/
  actLeft_hom :
    obj.actLeft ≫ carrierIso.hom =
      D.X ◁ carrierIso.hom ≫ (α_ D.X A.X D.X).inv ≫
        (c.β D.X).inv ▷ D.X ≫ (α_ A.X D.X D.X).hom ≫ A.X ◁ μ[D.X]
  /-- Formula for the right action, multiplying the two quotient factors. -/
  actRight_hom :
    obj.actRight ≫ carrierIso.hom =
      carrierIso.hom ▷ D.X ≫ (α_ A.X D.X D.X).hom ≫ A.X ◁ μ[D.X]

attribute [reassoc] ActionObject.actLeft_hom ActionObject.actRight_hom

section CentralAlgebra

attribute [local implicit_reducible] Functor.mapMon

/-- The action-object interface specialized to an actual commutative algebra in the centre. -/
abbrev CentralActionObject (L : CommMon (Center C)) (D : Mon C) :=
  ActionObject ((forget C).mapMon.obj L.toMon) D L.X.2

end CentralAlgebra

variable {A D : Mon C} {c : HalfBraiding A.X}

namespace ActionObject

/-- Carrier of the quotient-induced map from the central tensor action to the regular bimodule. -/
@[expose]
def dCarrier (P : ActionObject A D c) (q : A ⟶ D) :
    P.obj.X ⟶ D.X :=
  P.carrierIso.hom ≫ q.hom ▷ D.X ≫ μ[D.X]

/-- The quotient-induced carrier is right `D`-linear. -/
theorem dCarrier_right_linear (P : ActionObject A D c) (q : A ⟶ D) :
    P.obj.actRight ≫ P.dCarrier q = P.dCarrier q ▷ D.X ≫ (Bimod.regular D).actRight := by
  rw [dCarrier, P.actRight_hom_assoc]
  dsimp only [Bimod.regular]
  rw [whisker_exchange_assoc]
  monoidal
  simp

/-- The quotient-induced carrier is left `D`-linear.  This is where the centrality forced by the
epic quotient is used. -/
theorem dCarrier_left_linear (P : ActionObject A D c)
    (hc : (c.β A.X).hom ≫ μ[A.X] = μ[A.X]) (q : A ⟶ D) [Epi (A.X ◁ q.hom)] :
    P.obj.actLeft ≫ P.dCarrier q = D.X ◁ P.dCarrier q ≫ (Bimod.regular D).actLeft := by
  rw [dCarrier, P.actLeft_hom_assoc]
  dsimp only [Bimod.regular]
  rw [whisker_exchange_assoc, ← associator_naturality_left_assoc, ← MonObj.mul_assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    Category.assoc, quotient_centrality_inv c hc q]
  monoidal
  simp

/-- The actual quotient-induced morphism from the supplied central action to the regular
`D`-bimodule. -/
@[expose]
def d (P : ActionObject A D c) (hc : (c.β A.X).hom ≫ μ[A.X] = μ[A.X]) (q : A ⟶ D)
    [Epi (A.X ◁ q.hom)] : P.obj ⟶ Bimod.regular D where
  hom := P.dCarrier q
  left_act_hom := P.dCarrier_left_linear hc q
  right_act_hom := P.dCarrier_right_linear q

@[simp]
theorem d_hom (P : ActionObject A D c) (hc : (c.β A.X).hom ≫ μ[A.X] = μ[A.X])
    (q : A ⟶ D) [Epi (A.X ◁ q.hom)] : (P.d hc q).hom = P.dCarrier q :=
  rfl

end ActionObject

namespace CentralActionObject

attribute [local implicit_reducible] Functor.mapMon

/-- The quotient-induced bimodule morphism for an actual commutative algebra in the centre. -/
@[expose]
def d {L : CommMon (Center C)} {D : Mon C} (P : CentralActionObject L D)
    (q : (forget C).mapMon.obj L.toMon ⟶ D)
    [Epi (((forget C).mapMon.obj L.toMon).X ◁ q.hom)] : P.obj ⟶ Bimod.regular D :=
  ActionObject.d P (commMon_halfBraiding_mul L) q

@[simp]
theorem d_hom {L : CommMon (Center C)} {D : Mon C} (P : CentralActionObject L D)
    (q : (forget C).mapMon.obj L.toMon ⟶ D)
    [Epi (((forget C).mapMon.obj L.toMon).X ◁ q.hom)] :
    (P.d q).hom = P.carrierIso.hom ≫ q.hom ▷ D.X ≫ μ[D.X] :=
  rfl

end CentralActionObject

section Kernel

variable [Abelian C] [MonoidalPreadditive C] {A D : Mon C}

/-- Both multiplication actions on the ambient kernel of a monoid morphism factor through that
kernel.  Thus the kernel is a two-sided ideal in the sense used by the simplicity argument. -/
theorem kernel_mul_factorizations (f : A ⟶ D) :
    (∃ l : A.X ⊗ kernel f.hom ⟶ kernel f.hom,
        l ≫ kernel.ι f.hom = A.X ◁ kernel.ι f.hom ≫ μ[A.X]) ∧
      (∃ r : kernel f.hom ⊗ A.X ⟶ kernel f.hom,
        r ≫ kernel.ι f.hom = kernel.ι f.hom ▷ A.X ≫ μ[A.X]) := by
  constructor
  · refine ⟨kernel.lift _ _ ?_, kernel.lift_ι _ _ _⟩
    rw [Category.assoc, IsMonHom.mul_hom f.hom, tensorHom_def'_assoc,
      ← whiskerLeft_comp_assoc, kernel.condition]
    have hz : A.X ◁ (0 : kernel f.hom ⟶ D.X) = 0 := (tensorLeft A.X).map_zero _ _
    simp only [hz, zero_comp]
  · refine ⟨kernel.lift _ _ ?_, kernel.lift_ι _ _ _⟩
    rw [Category.assoc, IsMonHom.mul_hom f.hom, tensorHom_def_assoc,
      ← comp_whiskerRight_assoc, kernel.condition]
    have hz : (0 : kernel f.hom ⟶ D.X) ▷ A.X = 0 := (tensorRight A.X).map_zero _ _
    simp only [hz, zero_comp]

/-- A nonzero-target monoid morphism is monic when simplicity says that every actual two-sided
ideal kernel is either zero or all of the source.  The hypothesis consumes the two multiplication
factorizations, so the algebra-ideal step cannot be replaced by object-level simplicity. -/
theorem mono_of_kernel_ideal_dichotomy (f : A ⟶ D) (hD : ¬ IsZero D.X)
    (hSimple :
      ((∃ l : A.X ⊗ kernel f.hom ⟶ kernel f.hom,
          l ≫ kernel.ι f.hom = A.X ◁ kernel.ι f.hom ≫ μ[A.X]) ∧
        (∃ r : kernel f.hom ⊗ A.X ⟶ kernel f.hom,
          r ≫ kernel.ι f.hom = kernel.ι f.hom ▷ A.X ≫ μ[A.X])) →
        IsZero (kernel f.hom) ∨ IsIso (kernel.ι f.hom)) :
    Mono f.hom := by
  rcases hSimple (kernel_mul_factorizations f) with hK | hK
  · exact Preadditive.mono_of_isZero_kernel f.hom hK
  · have hf : f.hom = 0 := by
      apply (cancel_epi (kernel.ι f.hom)).mp
      rw [kernel.condition, comp_zero]
    have hone : η[D.X] = 0 := by
      rw [← IsMonHom.one_hom f.hom, hf, comp_zero]
    exact (hD (MonObj.one_eq_zero_iff.mp hone)).elim

end Kernel

section Dimension

variable [Abelian C] {X Y : C}

omit [MonoidalCategory C] in
/-- Exact additive positive dimensions upgrade an equal-dimension monomorphism to an isomorphism.
The equality `add` is the short-exact additivity receipt for this exact morphism, and `zero` is
the strict-positivity consequence used only for its actual cokernel. -/
theorem isIso_of_mono_of_natDimension (f : X ⟶ Y) [Mono f] (dim : C → ℕ)
    (add : dim X = dim Y + dim (cokernel f)) (eq : dim X = dim Y)
    (zero : dim (cokernel f) = 0 → IsZero (cokernel f)) : IsIso f := by
  have hdim : dim (cokernel f) = 0 := by
    omega
  have hzero := zero hdim
  have : Epi f := Abelian.epi_of_cokernel_π_eq_zero f (hzero.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi f

omit [MonoidalCategory C] in
/-- The dimension endpoint of the Lagrangian comparison: equal supplied squares give equal
dimensions, and short-exact additivity plus strict positivity kills the actual cokernel. -/
theorem isIso_of_mono_of_lagrangianNatDimension (f : X ⟶ Y) [Mono f] (dim : C → ℕ)
    (z : ℕ) (squareX : dim X * dim X = z) (squareY : dim Y * dim Y = z)
    (add : dim X = dim Y + dim (cokernel f))
    (zero : dim (cokernel f) = 0 → IsZero (cokernel f)) : IsIso f :=
  isIso_of_mono_of_natDimension f dim add (by
    rcases lt_trichotomy (dim X) (dim Y) with h | h | h
    · exact ((Nat.mul_self_lt_mul_self h).ne (squareX.trans squareY.symm)).elim
    · exact h
    · exact ((Nat.mul_self_lt_mul_self h).ne (squareY.trans squareX.symm)).elim) zero

end Dimension

section CommMonIso

variable [BraidedCategory C]

/-- Recover an isomorphism of commutative algebra objects from an isomorphism of its exact
underlying comparison map. -/
def commMonIsoOfUnderlying {L K : CommMon C} (f : L ⟶ K) [hf : IsIso f.hom.hom] : L ≅ K := by
  letI : IsIso ((CommMon.forget C).map f) := hf
  letI : IsIso f := isIso_of_reflects_iso f (CommMon.forget C)
  exact asIso f

end CommMonIso

section BimodRepresentatives

universe v₁ u₁

variable [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {D : Mon C} {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
  (F : E ⥤ Bimod D D) [F.Monoidal]

/-- The tensor unit of the bimodule endomorphism category is the regular bimodule. -/
theorem bimod_tensorUnit_eq_regular : 𝟙_ (Bimod D D) = Bimod.regular D :=
  rfl

/-- The representative map for the tensorator of a supplied central action: first quotient to the
relative tensor product, then apply the (invertible) tensorator. -/
def tensoratorRepresentativeπ (X Y : E) :
    (F.obj X).X ⊗ (F.obj Y).X ⟶ (F.obj (X ⊗ Y)).X :=
  Bimod.tensorπ (F.obj X) (F.obj Y) ≫ (Functor.LaxMonoidal.μ F X Y).hom

instance tensoratorRepresentativeπ_epi (X Y : E) : Epi (tensoratorRepresentativeπ F X Y) := by
  dsimp only [tensoratorRepresentativeπ]
  infer_instance

end BimodRepresentatives

section Transpose

attribute [local implicit_reducible] Functor.mapMon

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
  {B : Type u₂} [Category.{v₂} B] [MonoidalCategory B]
  {V : Type u₃} [Category.{v₃} V]
  {F : E ⥤ B} {I : B ⥤ E} {U : B ⥤ V}

/-- Verification data for the two equations used in monoidal transposition.  Multiplication is
checked only after precomposition by an explicit epimorphic representative map; for the central
quotient application this is the actual relative-tensor quotient map together with the supplied
carrier identifications. -/
structure TransportedMonoidChecks [F.OplaxMonoidal] (U : B ⥤ V) [U.Faithful]
    (M : Mon E) (N : Mon B)
    (d : F.obj M.X ⟶ N.X) where
  /-- The transported unit equation. -/
  one_d : F.map η[M.X] ≫ d = Functor.OplaxMonoidal.η F ≫ η[N.X]
  /-- Domain of representatives for the multiplication check. -/
  representatives : V
  /-- The epimorphic map from representatives to the transported multiplication domain. -/
  representativeπ : representatives ⟶ U.obj (F.obj (M.X ⊗ M.X))
  [representativeπ_epi : Epi representativeπ]
  /-- The multiplication equation on representatives. -/
  mul_d_representatives :
    representativeπ ≫ U.map (F.map μ[M.X] ≫ d) =
      representativeπ ≫
        U.map (Functor.OplaxMonoidal.δ F M.X M.X ≫ (d ⊗ₘ d) ≫ μ[N.X])

attribute [instance] TransportedMonoidChecks.representativeπ_epi

namespace TransportedMonoidChecks

/-- Cancellation of the actual representative quotient gives the transported multiplication
equation. -/
theorem mul_d [F.OplaxMonoidal] [U.Faithful] {M : Mon E} {N : Mon B}
    {d : F.obj M.X ⟶ N.X} (h : TransportedMonoidChecks U M N d) :
    F.map μ[M.X] ≫ d =
      Functor.OplaxMonoidal.δ F M.X M.X ≫ (d ⊗ₘ d) ≫ μ[N.X] := by
  apply U.map_injective
  apply (cancel_epi h.representativeπ).mp
  exact h.mul_d_representatives

end TransportedMonoidChecks

/-- The transpose of a morphism satisfying the two transported monoid equations, bundled as a
monoid morphism.  The equations are deliberately explicit: in the quotient application they are
proved after cancelling the relative tensor quotient map, rather than assumed as a bundled map. -/
@[expose]
def transposeMon (adj : F ⊣ I) [F.OplaxMonoidal] [I.LaxMonoidal] [hAdj : adj.IsMonoidal]
    (M : Mon E) (N : Mon B) (d : F.obj M.X ⟶ N.X)
    (one_d : F.map η[M.X] ≫ d = Functor.OplaxMonoidal.η F ≫ η[N.X])
    (mul_d : F.map μ[M.X] ≫ d =
      Functor.OplaxMonoidal.δ F M.X M.X ≫ (d ⊗ₘ d) ≫ μ[N.X]) :
    M ⟶ I.mapMon.obj N := by
  let _ := hAdj
  letI := Functor.monObjObj (F := I) N.X
  have hd : IsMonHom (adj.homEquiv M.X N.X d) :=
    (adj.isMonHom_homEquiv_iff d).2 ⟨one_d, mul_d⟩
  exact Mon.Hom.mk (adj.homEquiv M.X N.X d)

/-- Bundle the mate after the multiplication law has been verified on an explicit epimorphic
representative quotient. -/
def transposeMonOfChecks (adj : F ⊣ I) [F.OplaxMonoidal] [I.LaxMonoidal]
    [hAdj : adj.IsMonoidal] [U.Faithful] (M : Mon E) (N : Mon B)
    (d : F.obj M.X ⟶ N.X) (h : TransportedMonoidChecks U M N d) : M ⟶ I.mapMon.obj N := by
  let _ := hAdj
  exact transposeMon adj M N d h.one_d h.mul_d

@[simp]
theorem transposeMon_hom (adj : F ⊣ I) [F.OplaxMonoidal] [I.LaxMonoidal]
    [hAdj : adj.IsMonoidal]
    (M : Mon E) (N : Mon B) (d : F.obj M.X ⟶ N.X)
    (one_d : F.map η[M.X] ≫ d = Functor.OplaxMonoidal.η F ≫ η[N.X])
    (mul_d : F.map μ[M.X] ≫ d =
      Functor.OplaxMonoidal.δ F M.X M.X ≫ (d ⊗ₘ d) ≫ μ[N.X]) :
    (transposeMon adj M N d one_d mul_d).hom = adj.homEquiv M.X N.X d := by
  let _ := hAdj
  change adj.homEquiv M.X N.X d = adj.homEquiv M.X N.X d
  rfl

/-- Transposing back the quotient-induced comparison recovers its original bimodule map. -/
theorem map_transposeMon_hom_counit (adj : F ⊣ I)
    [F.OplaxMonoidal] [I.LaxMonoidal] [hAdj : adj.IsMonoidal]
    (M : Mon E) (N : Mon B) (d : F.obj M.X ⟶ N.X)
    (one_d : F.map η[M.X] ≫ d = Functor.OplaxMonoidal.η F ≫ η[N.X])
    (mul_d : F.map μ[M.X] ≫ d =
      Functor.OplaxMonoidal.δ F M.X M.X ≫ (d ⊗ₘ d) ≫ μ[N.X]) :
    F.map (transposeMon adj M N d one_d mul_d).hom ≫ adj.counit.app N.X = d := by
  let _ := hAdj
  rw [transposeMon_hom]
  exact (adj.homEquiv_counit M.X N.X (adj.homEquiv M.X N.X d)).symm.trans
    (Equiv.symm_apply_apply (adj.homEquiv M.X N.X) d)

end Transpose

section SuppliedCentralAction

attribute [local implicit_reducible] Functor.mapMon

variable [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {D : Mon C} {F : Center C ⥤ Bimod D D} [F.Monoidal]
  {L : CommMon (Center C)} (P : CentralActionObject L D)
  (e : F.obj L.X ≅ P.obj)
  (q : (forget C).mapMon.obj L.toMon ⟶ D)
  [Epi (((forget C).mapMon.obj L.toMon).X ◁ q.hom)]

/-- The comparison map with the supplied action value identified with the standard action
carrier. -/
@[expose]
def actionComparison : F.obj L.X ⟶ Bimod.regular D :=
  e.hom ≫ P.d q

/-- The same comparison with codomain written as the monoidal unit of bimodules. -/
@[expose]
def actionComparisonUnit : F.obj L.X ⟶ 𝟙_ (Bimod D D) :=
  actionComparison (F := F) P e q ≫ eqToHom (bimod_tensorUnit_eq_regular (D := D)).symm

/-- The actual relative-tensor representative map for the multiplication check. -/
def actionComparisonRepresentative :
    (F.obj L.X).X ⊗ (F.obj L.X).X ⟶ (F.obj (L.X ⊗ L.X)).X :=
  tensoratorRepresentativeπ (D := D) (F := F) (X := L.X) (Y := L.X)

instance actionComparisonRepresentative_epi :
    Epi (actionComparisonRepresentative (F := F) (L := L)) := by
  dsimp only [actionComparisonRepresentative]
  infer_instance

/-- Left side of the transported multiplication equation, on ambient carriers. -/
def actionComparisonMulLeft :
    (F.obj (L.X ⊗ L.X)).X ⟶ (𝟙_ (Bimod D D)).X :=
  (Bimod.forget D : Bimod D D ⥤ C).map
    (F.map μ[L.X] ≫ actionComparisonUnit (F := F) P e q)

/-- Right side of the transported multiplication equation, on ambient carriers. -/
def actionComparisonMulRight :
    (F.obj (L.X ⊗ L.X)).X ⟶ (𝟙_ (Bimod D D)).X :=
  (Bimod.forget D : Bimod D D ⥤ C).map
    (Functor.OplaxMonoidal.δ F L.X L.X ≫
      (actionComparisonUnit (F := F) P e q ⊗ₘ
        actionComparisonUnit (F := F) P e q) ≫
        μ[𝟙_ (Bimod D D)])

/-- The two explicit formula checks for the supplied strong monoidal action.  The multiplication
field is stated on the actual `tensorπ ≫ tensorator` representatives. -/
structure SuppliedCentralActionChecks : Prop where
  unit :
    F.map η[L.X] ≫ actionComparisonUnit (F := F) P e q =
      Functor.OplaxMonoidal.η F ≫ η[𝟙_ (Bimod D D)]
  multiplication_representatives :
    actionComparisonRepresentative (F := F) (L := L) ≫
        actionComparisonMulLeft (F := F) P e q =
      actionComparisonRepresentative (F := F) (L := L) ≫
        actionComparisonMulRight (F := F) P e q

namespace SuppliedCentralActionChecks

/-- The explicit action formulas supply exactly the quotient-aware checks used by monoidal
transposition. -/
def transported (h : SuppliedCentralActionChecks P e q) :
    TransportedMonoidChecks (Bimod.forget D : Bimod D D ⥤ C) L.toMon
      (Mon.trivial (Bimod D D))
      (actionComparisonUnit (F := F) P e q) where
  one_d := h.unit
  representatives := (F.obj L.X).X ⊗ (F.obj L.X).X
  representativeπ := actionComparisonRepresentative (F := F) (L := L)
  representativeπ_epi := actionComparisonRepresentative_epi (F := F) (L := L)
  mul_d_representatives := h.multiplication_representatives

end SuppliedCentralActionChecks

variable {I : Bimod D D ⥤ Center C} (adj : F ⊣ I) [I.LaxMonoidal] [adj.IsMonoidal]

/-- The central monoid comparison obtained by transposing the quotient-induced bimodule map after
the actual unit and relative-tensor representative checks. -/
def centralComparisonMon (h : SuppliedCentralActionChecks P e q) :
    L.toMon ⟶ I.mapMon.obj (Mon.trivial (Bimod D D)) :=
  transposeMonOfChecks adj L.toMon (Mon.trivial (Bimod D D))
    (actionComparisonUnit (F := F) P e q) h.transported

/-- Applying the supplied action and then its counit recovers the original quotient-induced
bimodule comparison. -/
theorem map_centralComparisonMon_hom_counit (h : SuppliedCentralActionChecks P e q) :
    F.map (centralComparisonMon P e q adj h).hom ≫ adj.counit.app (𝟙_ (Bimod D D)) =
      actionComparisonUnit (F := F) P e q := by
  exact map_transposeMon_hom_counit adj L.toMon (Mon.trivial (Bimod D D))
    (actionComparisonUnit (F := F) P e q) h.unit h.transported.mul_d

/-- Simplicity applied to the actual kernel ideal makes the native transposed comparison monic. -/
theorem centralComparisonMon_mono [Abelian (Center C)] [MonoidalPreadditive (Center C)]
    (h : SuppliedCentralActionChecks P e q)
    (hTarget : ¬ IsZero (I.mapMon.obj (Mon.trivial (Bimod D D))).X)
    (hSimple :
      ((∃ l : L.X ⊗ kernel (centralComparisonMon P e q adj h).hom ⟶
            kernel (centralComparisonMon P e q adj h).hom,
          l ≫ kernel.ι (centralComparisonMon P e q adj h).hom =
            L.X ◁ kernel.ι (centralComparisonMon P e q adj h).hom ≫ μ[L.X]) ∧
        (∃ r : kernel (centralComparisonMon P e q adj h).hom ⊗ L.X ⟶
            kernel (centralComparisonMon P e q adj h).hom,
          r ≫ kernel.ι (centralComparisonMon P e q adj h).hom =
            kernel.ι (centralComparisonMon P e q adj h).hom ▷ L.X ≫ μ[L.X])) →
        IsZero (kernel (centralComparisonMon P e q adj h).hom) ∨
          IsIso (kernel.ι (centralComparisonMon P e q adj h).hom)) :
    Mono (centralComparisonMon P e q adj h).hom :=
  mono_of_kernel_ideal_dichotomy (centralComparisonMon P e q adj h) hTarget hSimple

/-- The two supplied Lagrangian squares, exact additivity and positivity upgrade this exact
central comparison map from a monomorphism to an isomorphism. -/
theorem centralComparisonMon_isIso_of_lagrangian [Abelian (Center C)]
    (h : SuppliedCentralActionChecks P e q)
    [Mono (centralComparisonMon P e q adj h).hom]
    (dim : Center C → ℕ) (z : ℕ)
    (squareL : dim L.X * dim L.X = z)
    (squareI : dim (I.mapMon.obj (Mon.trivial (Bimod D D))).X *
      dim (I.mapMon.obj (Mon.trivial (Bimod D D))).X = z)
    (add : dim L.X = dim (I.mapMon.obj (Mon.trivial (Bimod D D))).X +
      dim (cokernel (centralComparisonMon P e q adj h).hom))
    (zero : dim (cokernel (centralComparisonMon P e q adj h).hom) = 0 →
      IsZero (cokernel (centralComparisonMon P e q adj h).hom)) :
    IsIso (centralComparisonMon P e q adj h).hom :=
  isIso_of_mono_of_lagrangianNatDimension
    (centralComparisonMon P e q adj h).hom dim z squareL squareI add zero

/-- Bundle the comparison as a morphism of commutative central algebras once the supplied
canonical commutative-algebra structure is identified with the monoid produced by the lax right
adjoint. -/
@[expose]
def centralComparisonCommMon (h : SuppliedCentralActionChecks P e q)
    (K : CommMon (Center C))
    (hK : K.toMon = I.mapMon.obj (Mon.trivial (Bimod D D))) : L ⟶ K :=
  CommMon.homMk
    (centralComparisonMon P e q adj h ≫ eqToHom hK.symm)

@[simp]
theorem centralComparisonCommMon_hom_hom (h : SuppliedCentralActionChecks P e q)
    (K : CommMon (Center C))
    (hK : K.toMon = I.mapMon.obj (Mon.trivial (Bimod D D))) :
    (centralComparisonCommMon P e q adj h K hK).hom.hom =
      (centralComparisonMon P e q adj h).hom ≫ (eqToHom hK.symm).hom :=
  rfl

/-- If the native comparison is invertible, so is its commutative-algebra packaging. -/
def centralComparisonCommMonIso (h : SuppliedCentralActionChecks P e q)
    (K : CommMon (Center C))
    (hK : K.toMon = I.mapMon.obj (Mon.trivial (Bimod D D)))
    [IsIso (centralComparisonMon P e q adj h).hom] : L ≅ K := by
  letI : IsIso (centralComparisonCommMon P e q adj h K hK).hom.hom := by
    rw [centralComparisonCommMon_hom_hom]
    infer_instance
  exact commMonIsoOfUnderlying (centralComparisonCommMon P e q adj h K hK)

/-- End-to-end Corollary 5.14 endpoint for the exact quotient-induced comparison: simplicity
gives monicity, the two supplied Lagrangian squares give invertibility, and the very same map is
returned as an isomorphism of commutative central algebras. -/
def centralComparisonCommMonIsoOfLagrangian [Abelian (Center C)]
    [MonoidalPreadditive (Center C)]
    (h : SuppliedCentralActionChecks P e q)
    (hTarget : ¬ IsZero (I.mapMon.obj (Mon.trivial (Bimod D D))).X)
    (hSimple :
      ((∃ l : L.X ⊗ kernel (centralComparisonMon P e q adj h).hom ⟶
            kernel (centralComparisonMon P e q adj h).hom,
          l ≫ kernel.ι (centralComparisonMon P e q adj h).hom =
            L.X ◁ kernel.ι (centralComparisonMon P e q adj h).hom ≫ μ[L.X]) ∧
        (∃ r : kernel (centralComparisonMon P e q adj h).hom ⊗ L.X ⟶
            kernel (centralComparisonMon P e q adj h).hom,
          r ≫ kernel.ι (centralComparisonMon P e q adj h).hom =
            kernel.ι (centralComparisonMon P e q adj h).hom ▷ L.X ≫ μ[L.X])) →
        IsZero (kernel (centralComparisonMon P e q adj h).hom) ∨
          IsIso (kernel.ι (centralComparisonMon P e q adj h).hom))
    (dim : Center C → ℕ) (z : ℕ)
    (squareL : dim L.X * dim L.X = z)
    (squareI : dim (I.mapMon.obj (Mon.trivial (Bimod D D))).X *
      dim (I.mapMon.obj (Mon.trivial (Bimod D D))).X = z)
    (add : dim L.X = dim (I.mapMon.obj (Mon.trivial (Bimod D D))).X +
      dim (cokernel (centralComparisonMon P e q adj h).hom))
    (zero : dim (cokernel (centralComparisonMon P e q adj h).hom) = 0 →
      IsZero (cokernel (centralComparisonMon P e q adj h).hom))
    (K : CommMon (Center C))
    (hK : K.toMon = I.mapMon.obj (Mon.trivial (Bimod D D))) : L ≅ K := by
  letI : Mono (centralComparisonMon P e q adj h).hom :=
    centralComparisonMon_mono P e q adj h hTarget hSimple
  letI : IsIso (centralComparisonMon P e q adj h).hom :=
    centralComparisonMon_isIso_of_lagrangian P e q adj h dim z squareL squareI add zero
  exact centralComparisonCommMonIso P e q adj h K hK

end SuppliedCentralAction

/-! ## Ordinary finite-group model -/

section FiniteGroupModel

variable {G : Type*} [Group G]

/-- The delta function at a group element, in the ordinary function-algebra model. -/
@[expose]
def groupDelta [DecidableEq G] (a : G) : G → ℤ := fun x ↦ if x = a then 1 else 0

/-- Left translation of functions, with the crossing convention used by the comparison. -/
@[expose]
def leftTranslate (g : G) (f : G → ℤ) : G → ℤ := fun x ↦ f (g * x)

/-- Evaluation at the identity, the ordinary algebra quotient in the model. -/
@[expose]
def evaluationAtOne (f : G → ℤ) : ℤ := f 1

/-- Evaluation at the identity is onto (constant functions give a section). -/
theorem evaluationAtOne_surjective : Function.Surjective (evaluationAtOne : (G → ℤ) → ℤ) :=
  fun z ↦ ⟨fun _ ↦ z, rfl⟩

@[simp]
theorem evaluationAtOne_one : evaluationAtOne (fun _ : G ↦ (1 : ℤ)) = 1 :=
  rfl

@[simp]
theorem evaluationAtOne_mul (f g : G → ℤ) :
    evaluationAtOne (f * g) = evaluationAtOne f * evaluationAtOne g :=
  rfl

/-- A delta function at a nonidentity element is distinct from the identity delta function. -/
theorem groupDelta_one_ne [DecidableEq G] (g : G) (hg : g ≠ 1) :
    groupDelta (1 : G) ≠ groupDelta g := by
  intro h
  have := congrFun h 1
  simp [groupDelta] at this
  exact hg this.symm

/-- Evaluation is not translation-invariant for a nontrivial group.  Thus the ordinary quotient
need not be a morphism in the centre carrying the translation half-braiding. -/
theorem evaluationAtOne_not_translation_invariant [DecidableEq G] (g : G) (hg : g ≠ 1) :
    evaluationAtOne (leftTranslate g (groupDelta g)) ≠ evaluationAtOne (groupDelta g) := by
  simp [evaluationAtOne, leftTranslate, groupDelta, Ne.symm hg]

/-- The concrete mate records the evaluations of all translates. -/
@[expose]
def translatesMate (f : G → ℤ) : G → ℤ :=
  fun g ↦ evaluationAtOne (leftTranslate g f)

/-- In the regular finite-group model, the mate is exactly the function-of-translates map. -/
@[simp]
theorem translatesMate_eq (f : G → ℤ) : translatesMate f = f := by
  funext g
  simp [translatesMate, evaluationAtOne, leftTranslate]

/-- Its identity component is the original quotient, which is the concrete counit equation. -/
@[simp]
theorem translatesMate_one (f : G → ℤ) :
    translatesMate f 1 = evaluationAtOne f := by
  simp [translatesMate, evaluationAtOne, leftTranslate]

end FiniteGroupModel

end CategoryTheory.Center.QuotientAdjunction
